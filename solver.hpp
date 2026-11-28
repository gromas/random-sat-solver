#pragma once
// solver.hpp — BranchCounter с локальным фронтом по score, сбалансированным корнем,
// селективным Top-K Lookahead и опциональной ортогонализацией.
//
// ВАЖНО:
//   * При любом возврате false из dpll() стек откатывается строго до внешнего marker.
//   * При SAT назначения НАМЕРЕННО сохраняются (модель для verify_model / внешнего кода).
//   * Lookahead: pick_var_lookahead сам назначает failed literal и общие следствия,
//     поэтому dpll перезапускает UP через `continue` в цикле for(;;), а НЕ рекурсией.

#include "formula.hpp"
#include <algorithm>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <optional>
#include <utility>
#include <vector>

class BranchCounter {
public:
    // ---- параметры ----
    double d1_ratio;            // доля использования N_1
    long long max_branch;
    long long w_score;
    int     la_topk = 0;        // Top-K Lookahead; 0 = выключен
    bool    ortho_enabled = false;  // по умолчанию OFF
    int     ortho_maxk = 3;

    // ---- счётчики ----
    long long n_branches = 0, up_conflicts = 0, empty_sat = 0;
    long long pick_2cnf = 0, pick_3cnf = 0, pick_fallback = 0;
    long long ortho_triggers = 0, ortho_clauses = 0, ortho_units = 0;
    long long ortho_dedup = 0, ortho_taut = 0, ortho_all_taut = 0;
    long long ortho_empty_guard = 0, dyn_node_conflicts = 0;
    long long la_calls = 0, la_failed_lit = 0, la_common = 0, la_unsat = 0;
    int dmax = 0;
    long long depth_sum = 0, depth_count = 0;
    std::vector<long long> var_hits;
    int n_vars_hint = 0;
    long long step_counter = 0;
    std::ofstream* node_log = nullptr;

    // ---- конструктор ----
    BranchCounter(double d1 = 1.0, long long mb = 1000000000LL, long long w = 1000)
        : d1_ratio(d1), max_branch(mb), w_score(w) {}

    void init_var_hits(int n) { n_vars_hint = n; var_hits.assign(n + 1, 0); }

    // ==================== ВЫБОР ФРОНТА ====================
    bool use_d1() {
        if (d1_ratio >= 1.0) return true;
        if (d1_ratio <= 0.0) return false;
        return (step_counter % 100) < (int)(d1_ratio * 100.0 + 0.5);
    }

    // N_1: max f.score[v]
    int pick_var_d1(const Formula& f, int last) {
        if (!last) return 0;
        int c = f.fill_neighbors_d1(last, f.neigh_d1_buffer.data());
        if (!c) return 0;
        int best = 0; long long ms = -1;
        for (int i = 0; i < c; ++i) {
            int v = f.neigh_d1_buffer[i];
            if (f.assignment[v]) continue;
            long long s = f.score[v];
            if (s > ms || (s == ms && (best == 0 || v < best))) { ms = s; best = v; }
        }
        return best;
    }
    // N_2: max f.score[v]
    int pick_var_d2(const Formula& f, int last) {
        if (!last) return 0;
        int c2 = f.fill_neighbors_d2(last, f.neigh_d2_buffer.data());
        if (!c2) return 0;
        int best = 0; long long ms = -1;
        for (int i = 0; i < c2; ++i) {
            int v = f.neigh_d2_buffer[i];
            if (f.assignment[v]) continue;
            long long s = f.score[v];
            if (s > ms || (s == ms && (best == 0 || v < best))) { ms = s; best = v; }
        }
        return best;
    }

    // Корневой хаб. При n_active_2cnf == 0 — сбалансированный выбор.
    int pick_var_global(Formula& f) {
        if (f.n_active_2cnf == 0) {
            int best = 0; long long best_val = -1;
            for (int v = 1; v <= f.n_vars; ++v) {
                if (f.assignment[v]) continue;
                if (f.d3[v] == 0) continue;
                long long bal = 100LL * f.pos_count[v] * f.neg_count[v];
                int c = f.fill_neighbors_d1(v, f.neigh_d1_buffer.data());
                long long nb = 0;
                for (int i = 0; i < c; ++i) nb += f.d3[f.neigh_d1_buffer[i]];
                long long val = bal + nb;
                if (val > best_val || (val == best_val && v < best)) { best_val = val; best = v; }
            }
            if (best) return best;
        }
        while (f.max_current_weight >= 0 && f.bucket_head[f.max_current_weight] == -1)
            f.max_current_weight--;
        if (f.max_current_weight < 0) return 0;
        int best = f.bucket_head[f.max_current_weight], cur = f.b_next[best];
        while (cur != -1) { if (cur < best) best = cur; cur = f.b_next[cur]; }
        return best;
    }

    int pick_var_with_p3(Formula& f) {
        while (f.max_current_weight >= 0 && f.bucket_head[f.max_current_weight] == -1)
            f.max_current_weight--;
        if (f.max_current_weight < 0) return 0;
        int bv = pick_var_global(f);
        if (bv) { if (f.d2[bv] == 0) pick_3cnf++; else pick_2cnf++; return bv; }
        pick_fallback++;
        return pick_var_global(f);
    }

    // ==================== LOOKAHEAD ====================
    // Возвращает:
    //   >0 — выбранная переменная;
    //   -1 — состояние изменено (failed literal или общие следствия), нужен перезапуск UP;
    //   -2 — узел UNSAT (обе ветви конфликтуют);
    //    0 — нет кандидатов.
    //
    // В ветках -1 метод САМ назначает необходимые переменные через f.assign(...),
    // поэтому dpll должен сделать `continue`, а не рекурсию.
    int pick_var_lookahead(Formula& f, int last_var, int depth, int k_top) {
        if (k_top <= 0) return 0;
        la_calls++;

        // ---------- 1. Локальный фронт N_1 (или N_2), с пометкой штампа ----------
        f.la_cands.clear();
        if (++f.la_local_epoch == 0) {                 // переполнение — сброс
            std::fill(f.la_local_stamp.begin(), f.la_local_stamp.end(), 0);
            f.la_local_epoch = 1;
        }

        if (last_var) {
            int c = f.fill_neighbors_d1(last_var, f.neigh_d1_buffer.data());
            if (!c) {                                  // N_1 пуста → N_2
                int c2 = f.fill_neighbors_d2(last_var, f.neigh_d2_buffer.data());
                for (int i = 0; i < c2; ++i) {
                    int v = f.neigh_d2_buffer[i];
                    if (!f.assignment[v]) f.la_cands.push_back(v);
                }
            } else {
                for (int i = 0; i < c; ++i) {
                    int v = f.neigh_d1_buffer[i];
                    if (!f.assignment[v]) f.la_cands.push_back(v);
                }
            }
        }

        // Сортировка локальных по score[v] desc, обрезка до k_top
        if (!f.la_cands.empty()) {
            std::sort(f.la_cands.begin(), f.la_cands.end(), [&](int a, int b) {
                if (f.score[a] != f.score[b]) return f.score[a] > f.score[b];
                return a < b;
            });
            if ((int)f.la_cands.size() > k_top) f.la_cands.resize(k_top);
        }

        // Пометка локальных штампом эпохи
        for (int v : f.la_cands) f.la_local_stamp[v] = f.la_local_epoch;
        int n_local = (int)f.la_cands.size();

        // ---------- 2. Добор до k_top из корзин (без дубликатов) ----------
        if (n_local < k_top) {
            int w = f.max_current_weight;
            while (w >= 0 && (int)f.la_cands.size() < k_top) {
                if (w >= f.bucket_cap) { --w; continue; }
                for (int v = f.bucket_head[w]; v != -1 && (int)f.la_cands.size() < k_top; v = f.b_next[v]) {
                    if (f.assignment[v]) continue;
                    if (f.score[v] == 0) continue;
                    if (f.la_local_stamp[v] == f.la_local_epoch) continue;
                    f.la_cands.push_back(v);
                }
                --w;
            }
        }
        if (f.la_cands.empty()) return 0;

        // ---------- 3. Двойной пробный прогон по всем кандидатам ----------
        int best_var = 0;
        long long best_val = -1;

        for (int idx = 0; idx < (int)f.la_cands.size(); ++idx) {
            int v = f.la_cands[idx];
            if (f.assignment[v]) continue;

            // Новая LA-эпоха для stamp-массива; без аллокаций.
            if (++f.la_epoch == 0) {
                std::fill(f.la_stamp.begin(), f.la_stamp.end(), 0);
                f.la_epoch = 1;
            }
            f.la_common.clear();

            long long gain[2] = {0, 0};
            bool   conflict[2] = {false, false};

            int before_assigned = f.n_assigned;
            int before_2cnf    = f.n_active_2cnf;

            for (int b = 0; b < 2; ++b) {
                size_t probe_marker = f.history.size();
                size_t dyn_marker    = f.clauses.size();

                int before_b_assigned = f.n_assigned;
                int before_b_2cnf     = f.n_active_2cnf;
                (void)before_b_assigned; (void)before_b_2cnf;

                bool ok = f.assign(v, b == 1, depth);
                if (ok) ok = f.unit_propagate(depth);

                if (!ok) {
                    conflict[b] = true;
                } else {
                    // Дельта-гейн: прирост назначенных и новых 2-CNF клозов
                    long long d_vars = f.n_assigned - before_assigned;
                    long long d_2cnf = std::max(0, f.n_active_2cnf - before_2cnf);
                    gain[b] = 10LL * d_vars + d_2cnf;

                    if (b == 0) {
                        for (int u : f.pending_list) {
                            if (u == v) continue;
                            if (f.assignment[u]) {
                                f.la_stamp[u] = f.la_epoch;
                                f.la_val[u]   = f.assignment[u];
                            }
                        }
                    } else {
                        for (int u : f.pending_list) {
                            if (u == v) continue;
                            if (f.assignment[u]
                                && f.la_stamp[u] == f.la_epoch
                                && f.la_val[u]   == f.assignment[u]) {
                                f.la_common.push_back(u);
                            }
                        }
                    }
                }

                f.undo_to_marker(probe_marker, depth);
                f.pop_dynamic_clauses_to(dyn_marker, depth);
            }

            // 3a. Двойной конфликт — для ЛЮБОГО кандидата
            if (conflict[0] && conflict[1]) { la_unsat++; return -2; }

            // 3b. Failed literal — для ЛЮБОГО кандидата
            if (conflict[0] && !conflict[1]) {
                la_failed_lit++;
                if (!f.assign(v, true, depth)) return -2;
                return -1;
            }
            if (!conflict[0] && conflict[1]) {
                la_failed_lit++;
                if (!f.assign(v, false, depth)) return -2;
                return -1;
            }

            // 3c. Общие следствия U(v) ∩ U(-v) — для ЛЮБОГО кандидата
            if (!f.la_common.empty()) {
                la_common++;
                bool failed = false;
                for (int u : f.la_common) {
                    if (f.assignment[u]) continue;
                    if (!f.assign(u, f.la_val[u] == 1, depth)) { failed = true; break; }
                }
                if (failed) return -2;
                return -1;
            }

            // 3d. Обновление best_var/best_val — ТОЛЬКО для локальных кандидатов
            //     (idx < n_local) или если локальных не было (n_local == 0).
            if (idx < n_local || n_local == 0) {
                long long val = gain[0] * gain[1] + 4LL * (gain[0] + gain[1]);
                if (val > best_val || (val == best_val && (best_var == 0 || v < best_var))) {
                    best_val = val; best_var = v;
                }
            }
        }
        return best_var;
    }

    // ==================== ОРТОГОНАЛИЗАЦИЯ ====================
    int build_neg_cofactor(const Cofactor& cf, int out[8][3], int outlen[8]) {
        if (cf.has_empty) return 0;
        int k = cf.count, combos = 1;
        for (int i = 0; i < k; ++i) combos *= cf.len[i];
        int nout = 0;
        for (int mask = 0; mask < combos; ++mask) {
            int rem = mask, lits[3], n = 0; bool taut = false;
            for (int i = 0; i < k && !taut; ++i) {
                int idx = rem % cf.len[i]; rem /= cf.len[i];
                int lit = -cf.lits[i][idx];
                bool dup = false;
                for (int j = 0; j < n; ++j) {
                    if (lits[j] == lit) { dup = true; break; }
                    if (lits[j] == -lit) { taut = true; break; }
                }
                if (!taut && !dup) lits[n++] = lit;
            }
            if (taut) { ortho_taut++; continue; }
            if (n == 0) { ortho_empty_guard++; return -1; }
            bool same = false;
            for (int t = 0; t < nout && !same; ++t) {
                if (outlen[t] != n) continue;
                bool eq = true;
                for (int i = 0; i < n && eq; ++i) {
                    bool f2 = false;
                    for (int j = 0; j < n; ++j) if (out[t][j] == lits[i]) { f2 = true; break; }
                    if (!f2) eq = false;
                }
                same = eq;
            }
            if (same) { ortho_dedup++; continue; }
            for (int i = 0; i < n; ++i) out[nout][i] = lits[i];
            outlen[nout] = n; nout++;
        }
        return nout;
    }

    // ==================== DPLL ====================
    std::optional<bool> dpll(Formula& f, int last_var = 0, int depth = 0) {
        if (depth > dmax) dmax = depth;
        depth_sum += depth; depth_count++;

        size_t marker = f.history.size();
        int a0 = f.n_assigned; (void)a0;

        int var = 0;

        // ---- UP + LA-перезапуск в цикле (без рекурсии) ----
        for (;;) {
            if (!f.unit_propagate(depth)) {
                up_conflicts++;
                f.undo_to_marker(marker, depth);
                return false;
            }
            int pl = f.pure_literal_assign(depth);
            if (pl < 0) {
                up_conflicts++;
                f.undo_to_marker(marker, depth);
                return false;
            }

            if (!f.has_active_clauses()) { empty_sat++; return true; }
            if (n_branches >= max_branch) return std::nullopt;

            var = 0;
            if (la_topk > 0) {
                int r = pick_var_lookahead(f, last_var, depth, la_topk);
                if (r == -2) { up_conflicts++; f.undo_to_marker(marker, depth); return false; }
                if (r == -1) continue;
                var = r;
            }
            if (!var) {
                bool try_d1 = use_d1(); step_counter++;
                if (last_var && try_d1) var = pick_var_d1(f, last_var);
                if (!var && last_var)   var = pick_var_d2(f, last_var);
                if (!var)               var = pick_var_with_p3(f);
            }
            if (!var) {
                assert(!f.has_active_clauses() &&
                       "pick_var вернул 0 при наличии активных клозов");
                return true;
            }
            break;  // выходим из цикла — дальше ветвление
        }

        if (var >= 1 && var <= n_vars_hint) var_hits[var]++;
        n_branches++;

        // ---- ортогонализация (OFF по умолчанию) ----
        Cofactor cp, cn;
        int chosen = 0;
        if (ortho_enabled) {
            int np = f.pos_count[var], nn = f.neg_count[var];
            if ((np >= 1 && np <= ortho_maxk) || (nn >= 1 && nn <= ortho_maxk)) {
                f.collect_cofactors(var, cp, cn, ortho_maxk);
                bool vp = cp.valid(), vn = cn.valid();
                if (vp && vn) {
                    if (cp.count != cn.count) chosen = (cp.count < cn.count) ? 1 : -1;
                    else if (cp.total != cn.total) chosen = (cp.total < cn.total) ? 1 : -1;
                    else chosen = -1;
                } else if (vp) chosen = 1;
                else if (vn) chosen = -1;
            }
        }
        bool first_val  = (chosen == 1) ? false : true;
        bool second_val = !first_val;
        const Cofactor& sel = (chosen == 1) ? cp : cn;

        size_t branch_marker = f.history.size();
        size_t dyn_marker    = f.clauses.size();

        // ---- первая ветка ----
        if (f.assign(var, first_val, depth)) {
            auto s = dpll(f, var, depth + 1);
            if (s.has_value() && *s) return true;
            if (!s.has_value()) {
                f.undo_to_marker(branch_marker, depth);
                f.pop_dynamic_clauses_to(dyn_marker, depth);
                f.undo_to_marker(marker, depth);
                return std::nullopt;
            }
        }
        f.undo_to_marker(branch_marker, depth);
        f.pop_dynamic_clauses_to(dyn_marker, depth);

        // ---- ортогонализация: только после доказанного UNSAT первой ветки ----
        bool guard_unsat = false;
        if (chosen != 0) {
            ortho_triggers++;
            int out[8][3], ol[8];
            int nout = build_neg_cofactor(sel, out, ol);
            if (nout < 0) guard_unsat = true;
            else {
                f.current_touched_epoch++; f.touched_vars.clear();
                for (int t = 0; t < nout; ++t) {
                    if (f.has_same_active_clause(out[t], ol[t])) { ortho_dedup++; continue; }
                    f.add_dynamic_clause(out[t], ol[t]);
                    ortho_clauses++; if (ol[t] == 1) ortho_units++;
                }
                f.flush_buckets(depth);
            }
        }
        if (guard_unsat) {
            f.pop_dynamic_clauses_to(dyn_marker, depth);
            f.undo_to_marker(marker, depth);
            return false;
        }

        // ---- вторая ветка ----
        if (f.assign(var, second_val, depth)) {
            auto s = dpll(f, var, depth + 1);
            if (s.has_value() && *s) return true;
            if (!s.has_value()) {
                f.undo_to_marker(branch_marker, depth);
                f.pop_dynamic_clauses_to(dyn_marker, depth);
                f.undo_to_marker(marker, depth);
                return std::nullopt;
            }
        }
        f.undo_to_marker(branch_marker, depth);
        f.pop_dynamic_clauses_to(dyn_marker, depth);
        f.undo_to_marker(marker, depth);
        return false;
    }
};