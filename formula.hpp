#pragma once
// formula.hpp — структуры Clause/UndoOp/SegHistory/Cofactor и класс Formula.
// Инварианты корзинной очереди и чистого отката закреплены в assign()/flush_buckets()/undo_to_marker().

#include "stats.hpp" 

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <limits>
#include <vector>
#include <iostream>

inline int iabs(int x) { int mask = x >> 31; return (x ^ mask) - mask; }

struct UndoOp {
    enum Type : uint8_t { ASSIGN = 0, REMOVE_CLAUSE = 1, SHORTEN_CLAUSE = 2 };
    Type type; int id; int swap_pos; int old_size;
};

class SegHistory {
    static constexpr size_t CHUNK = 1u << 20;
    std::vector<std::vector<UndoOp>> chunks; size_t total_ = 0;
public:
    SegHistory() { chunks.emplace_back(); chunks.back().reserve(CHUNK); }
    inline void push_back(const UndoOp& op) {
        if (chunks.back().size() >= CHUNK) { chunks.emplace_back(); chunks.back().reserve(CHUNK); }
        chunks.back().push_back(op); total_++;
    }
    inline UndoOp back() const { return chunks.back().back(); }
    inline void pop_back() {
        chunks.back().pop_back();
        if (chunks.back().empty() && chunks.size() > 1) chunks.pop_back();
        total_--;
    }
    inline size_t size() const { return total_; }
    size_t n_chunks() const { return chunks.size(); }
};

struct Clause {
    int lits[3]; int current_size; int orig_size; bool is_unit = false;
};

struct Cofactor {
    int len[3] = {0,0,0};
    int lits[3][2] = {{0,0},{0,0},{0,0}};
    int count = 0, total = 0;
    bool overflow = false, has_empty = false;
    bool valid() const { return !overflow && count >= 1; }
};

class Formula {
public:
    // ---- конфигурация ----
    int n_vars = 0;
    int heur_mode = 0;            // 0 = linear (w_mult*d2 + 20*d3), 1 = square
    long long w_mult = 129;       // соответствует w≈6.45
    long long w3_mult = 20;       // множитель для d3
    int ortho_maxk = 3;           // максимум литералов в кофакторе

    static constexpr int MAX_WEIGHT = 300000;
    static constexpr int DYN_SLACK  = 1024;

    // ---- статические клозы ----
    std::vector<Clause> clauses;
    int n_static_clauses = 0;

    // CSR-индекс: occ_data[occ_start[v] .. occ_start[v+1]) — индексы клозов, содержащих литерал v
    std::vector<int> occ_data, occ_start;
    std::vector<uint64_t> active_bits; int active_words = 0;

    // ---- динамический пул ----
    std::vector<char> dyn_active;
    std::vector<std::vector<int>> dyn_occ;
    long long dyn_max = 0, dyn_occ_anomaly = 0;

    // ---- назначение ----
    std::vector<char> assignment; int n_assigned = 0;

    // ---- счётчики ----
    std::vector<int> d2, d3;
    std::vector<long long> score;
    std::vector<int> pos_count, neg_count;
    int n_active_clauses = 0, n_active_2cnf = 0, n_active_3cnf = 0;

    // ---- unit-list ----
    std::vector<int> unit_next, unit_prev; int unit_head = -1, unit_count = 0;

    // ---- корзинная очередь ----
    std::vector<int> bucket_head, b_next, b_prev, current_bucket_idx;
    int bucket_cap = MAX_WEIGHT, deg_max = 0;
    int max_current_weight = 0;
    long long score_clamp = 0;
    std::vector<int> touched_vars, touched_epoch; int current_touched_epoch = 0;
    bool relink_skip = true;

    // ---- pure ----
    std::vector<uint64_t> pure_bits; int pure_words = 0;

    // ---- pending (для UP) ----
    std::vector<char> pending; std::vector<int> pending_epoch; int current_epoch = 0;
    std::vector<int> pending_list; size_t pending_head = 0; bool conflict_flag = false;

    // ---- history ----
    SegHistory history;

    // ---- вспомогательные буферы для N_1/N_2 ----
    mutable std::vector<char> neigh_visited;
    mutable std::vector<int> neigh_d1_buffer, neigh_d2_buffer;

    // ---- буферы для lookahead (переиспользуемые) ----
    std::vector<int> la_cands;
    std::vector<int> la_stamp;    // эпохи выведенных переменных
    std::vector<char> la_val;     // значения выведенных переменных
    int la_epoch = 0;
    std::vector<int> la_common;   // пересечение U(v) ∩ U(-v)

    // ---- stamp для двухконтурной схемы lookahead (локальный фронт) ----
    std::vector<int> la_local_stamp;    // штамп принадлежности к локальному фронту
    int              la_local_epoch = 0;

    // ---- конструктор ----
    Formula(int vars, const std::vector<std::vector<int>>& cl, int heur = 0,
            long long wm = 129);

    // ---- базовые ----
    inline bool is_active(int cid) const {
        if (cid < n_static_clauses) return (active_bits[cid >> 6] >> (cid & 63)) & 1ULL;
        return dyn_active[cid - n_static_clauses] != 0;
    }
    inline void set_active(int cid, bool v) {
        if (cid < n_static_clauses) {
            uint64_t m = 1ULL << (cid & 63);
            if (v) active_bits[cid >> 6] |= m; else active_bits[cid >> 6] &= ~m;
        } else dyn_active[cid - n_static_clauses] = v ? 1 : 0;
    }
    inline size_t dyn_size() const { return clauses.size() - n_static_clauses; }

    // ---- unit list ----
    inline void unit_list_add(int cid) {
        unit_next[cid] = unit_head; unit_prev[cid] = -1;
        if (unit_head != -1) unit_prev[unit_head] = cid;
        unit_head = cid; unit_count++;
    }
    inline void unit_list_remove(int cid) {
        int p = unit_prev[cid], n = unit_next[cid];
        if (p != -1) unit_next[p] = n; else unit_head = n;
        if (n != -1) unit_prev[n] = p;
        unit_prev[cid] = -1; unit_next[cid] = -1; unit_count--;
    }

    // ---- pure ----
    inline void pure_set(int v)   { pure_bits[v >> 6] |=  (1ULL << (v & 63)); }
    inline void pure_clear(int v) { pure_bits[v >> 6] &= ~(1ULL << (v & 63)); }
    inline void pure_upd(int v) {
        if (assignment[v]) { pure_clear(v); return; }
        int p = pos_count[v], n = neg_count[v];
        if ((p > 0 && n == 0) || (n > 0 && p == 0)) pure_set(v); else pure_clear(v);
    }

    // ---- touched ----
    inline void touch_variable(int v) {
        if (assignment[v]) return;
        if (touched_epoch[v] != current_touched_epoch) {
            touched_epoch[v] = current_touched_epoch; touched_vars.push_back(v);
        }
    }

    // ---- score ----
    inline long long calc_score(int v) const {
        long long a = d2[v], b = d3[v];
        long long s = (heur_mode == 0) ? (w_mult * a + w3_mult * b) : (a * a + b);
        if (s < 0) s = 0;
        if (s >= bucket_cap) { const_cast<Formula*>(this)->score_clamp++; s = bucket_cap - 1; }
        return s;
    }
    inline void inc_d2(int v) { d2[v]++; touch_variable(v); }
    inline void dec_d2(int v) { d2[v]--; touch_variable(v); }
    inline void inc_d3(int v) { d3[v]++; touch_variable(v); }
    inline void dec_d3(int v) { d3[v]--; touch_variable(v); }

    // ---- buckets ----
    void flush_buckets(int depth);
    void rebuild_buckets_from_scores();  // полная перестройка (для тестов)

    // ---- enqueue ----
    inline void enqueue(int var, char val) {
        if (assignment[var]) { if (assignment[var] != val) conflict_flag = true; return; }
        if (pending_epoch[var] == current_epoch) { if (pending[var] != val) conflict_flag = true; return; }
        pending[var] = val; pending_epoch[var] = current_epoch; pending_list.push_back(var);
    }

    // ---- dynamic clauses ----
    int  add_dynamic_clause(const int* lits, int k);
    void pop_dynamic_clauses_to(size_t target, int depth);
    bool has_same_active_clause(const int* lits, int k) const;
    void collect_cofactors(int var, Cofactor& pos, Cofactor& neg, int maxk) const;

    // ---- undo / assign ----
    void undo_to_marker(size_t marker, int depth);
    bool assign(int var, bool value, int depth);

    // ---- propagation ----
    bool unit_propagate(int depth);
    int  pure_literal_assign(int depth);

    inline bool has_active_clauses() const { return n_active_clauses > 0; }

    // ---- N_1 / N_2 ----
    int fill_neighbors_d1(int var, int* out) const;
    int fill_neighbors_d2(int var, int* out) const;

    CascadeStats casc;

    // ---- верификация модели ----
    // Проверяет, что каждый исходный клоз выполнен. При нарушении — abort.
    bool verify_model(const std::vector<std::vector<int>>& orig_clauses) const;
};

// ======================= formula.hpp (продолжение) =======================

inline Formula::Formula(int vars, const std::vector<std::vector<int>>& cl,
                        int heur, long long wm) {
    n_vars = vars; heur_mode = heur; w_mult = wm;
    assignment.assign(n_vars + 1, 0); n_assigned = 0;

    clauses.reserve(cl.size() + 64);
    for (const auto& src : cl) {
        Clause c; int sz = (int)src.size(); if (sz > 3) sz = 3;
        c.current_size = sz; c.orig_size = sz;
        c.lits[0] = c.lits[1] = c.lits[2] = 0;
        for (int j = 0; j < sz; ++j) c.lits[j] = src[j];
        clauses.push_back(c);
    }
    n_static_clauses = (int)clauses.size();
    int nc = n_static_clauses;
    active_words = (nc + 63) / 64; active_bits.assign(active_words, 0);
    for (int cid = 0; cid < nc; ++cid) active_bits[cid >> 6] |= (1ULL << (cid & 63));

    // CSR
    occ_start.assign(n_vars + 2, 0);
    for (int cid = 0; cid < nc; ++cid)
        for (int i = 0; i < clauses[cid].current_size; ++i)
            occ_start[iabs(clauses[cid].lits[i]) + 1]++;
    for (int v = 1; v <= n_vars + 1; ++v) occ_start[v] += occ_start[v - 1];
    occ_data.resize(occ_start[n_vars + 1]);
    { std::vector<int> op = occ_start;
      for (int cid = 0; cid < nc; ++cid)
        for (int i = 0; i < clauses[cid].current_size; ++i)
            occ_data[op[iabs(clauses[cid].lits[i])]++] = cid; }

    deg_max = 0;
    for (int v = 1; v <= n_vars; ++v) deg_max = std::max(deg_max, occ_start[v + 1] - occ_start[v]);

    long long dm = deg_max + DYN_SLACK, cap;
    if (heur_mode == 0) cap = w_mult * dm + w3_mult * dm + 2;
    else                cap = dm * dm + dm + 2;
    if (cap < 512) cap = 512;
    if (cap > MAX_WEIGHT) cap = MAX_WEIGHT;
    bucket_cap = (int)cap;

    d2.assign(n_vars + 1, 0); d3.assign(n_vars + 1, 0); score.assign(n_vars + 1, 0);
    pos_count.assign(n_vars + 1, 0); neg_count.assign(n_vars + 1, 0);
    pending.assign(n_vars + 1, 0); pending_epoch.assign(n_vars + 1, 0);
    pending_list.reserve(n_vars);
    unit_next.assign(nc, -1); unit_prev.assign(nc, -1);
    unit_next.reserve(nc + 4096); unit_prev.reserve(nc + 4096);
    dyn_occ.resize(n_vars + 1);
    neigh_visited.assign(n_vars + 1, 0);
    neigh_d1_buffer.resize(n_vars + 1); neigh_d2_buffer.resize(n_vars + 1);
    touched_epoch.assign(n_vars + 1, 0); touched_vars.reserve(n_vars + 1);
    pure_words = (n_vars >> 6) + 1; pure_bits.assign(pure_words, 0ULL);

    la_cands.reserve(n_vars + 1);
    la_stamp.assign(n_vars + 1, 0); la_val.assign(n_vars + 1, 0);
    la_common.reserve(n_vars + 1);
    la_local_stamp.assign(n_vars + 1, 0);
    la_local_epoch = 0;    

    for (int cid = 0; cid < nc; ++cid) {
        auto& c = clauses[cid]; n_active_clauses++;
        if (c.current_size == 3) n_active_3cnf++;
        else if (c.current_size == 2) n_active_2cnf++;
        else if (c.current_size == 1) { c.is_unit = true; unit_list_add(cid); }
        if (c.current_size == 2) for (int i = 0; i < c.current_size; ++i) d2[iabs(c.lits[i])]++;
        else if (c.current_size == 3) for (int i = 0; i < c.current_size; ++i) d3[iabs(c.lits[i])]++;
        for (int i = 0; i < c.current_size; ++i) {
            int lit = c.lits[i], v = iabs(lit);
            if (lit > 0) pos_count[v]++; else neg_count[v]++;
        }
    }
    for (int v = 1; v <= n_vars; ++v) { score[v] = calc_score(v); pure_upd(v); }

    bucket_head.assign(bucket_cap, -1);
    b_next.assign(n_vars + 1, -1); b_prev.assign(n_vars + 1, -1);
    current_bucket_idx.assign(n_vars + 1, 0); max_current_weight = 0;
    for (int v = 1; v <= n_vars; ++v) {
        int s = (int)score[v]; int head = bucket_head[s];
        b_next[v] = head; if (head != -1) b_prev[head] = v;
        bucket_head[s] = v; b_prev[v] = -1; current_bucket_idx[v] = s;
        if (s > max_current_weight) max_current_weight = s;
    }
}

inline void Formula::flush_buckets(int depth) {
    (void)depth;
    for (int v : touched_vars) {
        if (assignment[v]) continue;
        pure_upd(v);
        long long ns = calc_score(v);
        int ob = current_bucket_idx[v];
        // Инвариант: если ob < 0 — переменная не в корзине (например, извлечена assign()).
        if (ob >= 0) {
            if (relink_skip && ns == ob) { score[v] = ns; continue; }
            int p = b_prev[v], n = b_next[v];
            if (p != -1) b_next[p] = n; else bucket_head[ob] = n;
            if (n != -1) b_prev[n] = p;
            b_next[v] = b_prev[v] = -1;
        }
        score[v] = ns;
        int head = bucket_head[ns];
        b_next[v] = head; if (head != -1) b_prev[head] = v;
        bucket_head[ns] = v; b_prev[v] = -1; current_bucket_idx[v] = (int)ns;
        if (ns > max_current_weight) max_current_weight = (int)ns;
    }
}

inline void Formula::rebuild_buckets_from_scores() {
    bucket_head.assign(bucket_cap, -1);
    b_next.assign(n_vars + 1, -1); b_prev.assign(n_vars + 1, -1);
    current_bucket_idx.assign(n_vars + 1, -1);
    max_current_weight = 0;
    for (int v = 1; v <= n_vars; ++v) {
        if (assignment[v]) continue;
        long long s = score[v];
        if (s >= bucket_cap) s = bucket_cap - 1;
        int head = bucket_head[s];
        b_next[v] = head; if (head != -1) b_prev[head] = v;
        bucket_head[s] = v; b_prev[v] = -1; current_bucket_idx[v] = (int)s;
        if (s > max_current_weight) max_current_weight = (int)s;
    }
}

inline int Formula::add_dynamic_clause(const int* lits, int k) {
    int cid = (int)clauses.size();
    Clause c; c.lits[0] = c.lits[1] = c.lits[2] = 0;
    for (int i = 0; i < k; ++i) c.lits[i] = lits[i];
    c.current_size = k; c.orig_size = k; c.is_unit = (k == 1);
    clauses.push_back(c); dyn_active.push_back(1);
    unit_next.push_back(-1); unit_prev.push_back(-1);
    n_active_clauses++;
    if (k == 3) n_active_3cnf++; else if (k == 2) n_active_2cnf++;
    for (int i = 0; i < k; ++i) {
        int lit = lits[i], v = iabs(lit);
        dyn_occ[v].push_back(cid);
        if (k == 2) inc_d2(v); else if (k == 3) inc_d3(v);
        if (lit > 0) pos_count[v]++; else neg_count[v]++;
        touch_variable(v);
    }
    if (k == 1) unit_list_add(cid);
    long long d = (long long)dyn_size(); if (d > dyn_max) dyn_max = d;
    return cid;
}

inline void Formula::pop_dynamic_clauses_to(size_t target, int depth) {
    if (clauses.size() <= target) return;
    current_touched_epoch++; touched_vars.clear();
    while (clauses.size() > target) {
        int cid = (int)clauses.size() - 1;
        Clause& cl = clauses[cid];
        int cs = cl.current_size, os = cl.orig_size;
        bool act = is_active(cid);
        if (cl.is_unit) { unit_list_remove(cid); cl.is_unit = false; }
        if (act) {
            n_active_clauses--;
            if (cs == 3) n_active_3cnf--; else if (cs == 2) n_active_2cnf--;
        }
        for (int i = 0; i < os; ++i) {
            int lit = cl.lits[i], v = iabs(lit);
            if (act && i < cs) {
                if (cs == 2) dec_d2(v); else if (cs == 3) dec_d3(v);
                if (lit > 0) pos_count[v]--; else neg_count[v]--;
            }
            touch_variable(v);
            auto& vo = dyn_occ[v];
            if (!vo.empty() && vo.back() == cid) vo.pop_back();
            else {
                dyn_occ_anomaly++;
                for (size_t j = vo.size(); j-- > 0; )
                    if (vo[j] == cid) { vo.erase(vo.begin() + j); break; }
            }
        }
        clauses.pop_back(); dyn_active.pop_back();
        unit_next.pop_back(); unit_prev.pop_back();
    }
    flush_buckets(depth);
}

inline bool Formula::has_same_active_clause(const int* lits, int k) const {
    int v0 = iabs(lits[0]);
    auto chk = [&](int cid) -> bool {
        if (!is_active(cid)) return false;
        const Clause& c = clauses[cid];
        if (c.current_size != k) return false;
        for (int i = 0; i < k; ++i) {
            bool f = false;
            for (int j = 0; j < k; ++j) if (c.lits[j] == lits[i]) { f = true; break; }
            if (!f) return false;
        }
        return true;
    };
    for (int i = occ_start[v0]; i < occ_start[v0 + 1]; ++i) if (chk(occ_data[i])) return true;
    for (int cid : dyn_occ[v0]) if (chk(cid)) return true;
    return false;
}

inline void Formula::collect_cofactors(int var, Cofactor& pos, Cofactor& neg, int maxk) const {
    auto handle = [&](int cid) {
        if (!is_active(cid)) return;
        const Clause& cl = clauses[cid];
        int cs = cl.current_size, sign = 0;
        for (int i = 0; i < cs; ++i)
            if (iabs(cl.lits[i]) == var) { sign = cl.lits[i] > 0 ? 1 : -1; break; }
        if (!sign) return;
        Cofactor& cf = (sign > 0) ? pos : neg;
        if (cf.overflow) return;
        if (cf.count >= maxk) { cf.overflow = true; return; }
        int tmp[3], n = 0;
        for (int i = 0; i < cs; ++i) { int l = cl.lits[i]; if (iabs(l) != var) tmp[n++] = l; }
        if (n == 0) { cf.has_empty = true; cf.len[cf.count] = 0; cf.count++; return; }
        if (n > 2) { cf.overflow = true; return; }
        cf.len[cf.count] = n;
        for (int i = 0; i < n; ++i) cf.lits[cf.count][i] = tmp[i];
        cf.count++; cf.total += n;
    };
    for (int i = occ_start[var]; i < occ_start[var + 1]; ++i) handle(occ_data[i]);
    for (int cid : dyn_occ[var]) handle(cid);
}

inline void Formula::undo_to_marker(size_t marker, int depth) {
    current_touched_epoch++; touched_vars.clear();
    while (history.size() > marker) {
        UndoOp op = history.back(); history.pop_back();
        if (op.type == UndoOp::ASSIGN) {
            assignment[op.id] = 0; n_assigned--; touch_variable(op.id);
        } else if (op.type == UndoOp::REMOVE_CLAUSE) {
            set_active(op.id, true);
            Clause& cl = clauses[op.id]; n_active_clauses++;
            int cs = cl.current_size;
            if (cs == 3) { n_active_3cnf++;
                for (int i = 0; i < cs; ++i) { int l = cl.lits[i], v = iabs(l); inc_d3(v); if (l > 0) pos_count[v]++; else neg_count[v]++; }
            } else if (cs == 2) { n_active_2cnf++;
                for (int i = 0; i < cs; ++i) { int l = cl.lits[i], v = iabs(l); inc_d2(v); if (l > 0) pos_count[v]++; else neg_count[v]++; }
            } else if (cs == 1) {
                if (!cl.is_unit) { cl.is_unit = true; unit_list_add(op.id); }
                int l = cl.lits[0], v = iabs(l); if (l > 0) pos_count[v]++; else neg_count[v]++;
                touch_variable(v);
            }
        } else {
            Clause& cl = clauses[op.id];
            int cur = cl.current_size, old = op.old_size;
            if (op.swap_pos != -1 && op.swap_pos != old - 1)
                std::swap(cl.lits[op.swap_pos], cl.lits[old - 1]);
            cl.current_size = old;
            int rl = (op.swap_pos != -1 && op.swap_pos != old - 1) ? cl.lits[op.swap_pos] : cl.lits[old - 1];
            int vr = iabs(rl);
            if (cur == 2 && old == 3) {
                n_active_2cnf--; n_active_3cnf++;
                for (int i = 0; i < old; ++i) { int l = cl.lits[i], v = iabs(l); inc_d3(v); if (v != vr) dec_d2(v); }
            } else if (cur == 1 && old == 2) {
                if (cl.is_unit) { unit_list_remove(op.id); cl.is_unit = false; }
                n_active_2cnf++;
                for (int i = 0; i < old; ++i) { int l = cl.lits[i], v = iabs(l); inc_d2(v); }
            } else if (cur == 0 && old == 1) {
                if (!cl.is_unit) { cl.is_unit = true; unit_list_add(op.id); }
            }
            if (rl > 0) pos_count[vr]++; else neg_count[vr]++;
            touch_variable(vr);
        }
    }
    flush_buckets(depth);
}

inline bool Formula::assign(int var, bool value, int depth) {
    current_touched_epoch++; touched_vars.clear();
    // === Инвариант: извлекаем из корзины, помечаем -1 ===
    {
        int ob = current_bucket_idx[var];
        if (ob >= 0) {
            int pb = b_prev[var], nb = b_next[var];
            if (pb != -1) b_next[pb] = nb; else bucket_head[ob] = nb;
            if (nb != -1) b_prev[nb] = pb;
        }
        b_next[var] = b_prev[var] = -1;
        current_bucket_idx[var] = -1;
    }
    assignment[var] = value ? 1 : 2; n_assigned++; pure_clear(var);
    history.push_back({UndoOp::ASSIGN, var, 0, 0});

    auto process = [&](int cid) -> bool {
        if (!is_active(cid)) return true;
        Clause& cl = clauses[cid];
        int sz = cl.current_size, pos = -1; bool sm = false;
        for (int j = 0; j < sz; ++j)
            if (iabs(cl.lits[j]) == var) { pos = j; sm = ((cl.lits[j] > 0) == value); break; }
        if (pos == -1) return true;
        if (sm) {
            n_active_clauses--;
            if (sz == 3) { n_active_3cnf--;
                for (int j = 0; j < sz; ++j) { int l = cl.lits[j], v = iabs(l); dec_d3(v); if (l > 0) pos_count[v]--; else neg_count[v]--; }
            } else if (sz == 2) { n_active_2cnf--;
                for (int j = 0; j < sz; ++j) { int l = cl.lits[j], v = iabs(l); dec_d2(v); if (l > 0) pos_count[v]--; else neg_count[v]--; }
            } else if (sz == 1) {
                if (cl.is_unit) { unit_list_remove(cid); cl.is_unit = false; }
                int l = cl.lits[0], v = iabs(l); if (l > 0) pos_count[v]--; else neg_count[v]--;
                touch_variable(v);
            }
            set_active(cid, false);
            history.push_back({UndoOp::REMOVE_CLAUSE, cid, 0, 0});
        } else {
            int old = sz, rl = cl.lits[pos], vr = iabs(rl);
            if (pos != old - 1) std::swap(cl.lits[pos], cl.lits[old - 1]);
            if (old == 3) { n_active_3cnf--; n_active_2cnf++;
                for (int j = 0; j < old; ++j) { int l = cl.lits[j], v = iabs(l); dec_d3(v); if (v != vr) inc_d2(v); }
            } else if (old == 2) { n_active_2cnf--;
                for (int j = 0; j < old; ++j) { int l = cl.lits[j], v = iabs(l); dec_d2(v); }
                if (!cl.is_unit) { cl.is_unit = true; unit_list_add(cid); }
            } else if (old == 1) {
                if (cl.is_unit) { unit_list_remove(cid); cl.is_unit = false; }
            }
            cl.current_size = old - 1;
            if (rl > 0) pos_count[vr]--; else neg_count[vr]--;
            touch_variable(vr);
            history.push_back({UndoOp::SHORTEN_CLAUSE, cid, pos, old});
            if (cl.current_size == 0) return false;
            if (cl.current_size == 1) { int l = cl.lits[0]; enqueue(iabs(l), (l > 0) ? 1 : 2); }
        }
        return true;
    };

    for (int i = occ_start[var]; i < occ_start[var + 1]; ++i)
        if (!process(occ_data[i])) { flush_buckets(depth); return false; }
    for (int cid : dyn_occ[var])
        if (!process(cid)) { flush_buckets(depth); return false; }
    flush_buckets(depth);
    return true;
}

inline bool Formula::unit_propagate(int depth) {
    current_epoch++;
    if (current_epoch == 0) { std::fill(pending_epoch.begin(), pending_epoch.end(), 0); current_epoch = 1; }
    pending_list.clear(); pending_head = 0; conflict_flag = false;
    for (int cid = unit_head; cid != -1; cid = unit_next[cid]) {
        const Clause& c = clauses[cid];
        if (!is_active(cid) || !c.is_unit || c.current_size != 1) continue;
        int lit = c.lits[0]; enqueue(iabs(lit), (lit > 0) ? 1 : 2);
        if (conflict_flag) return false;
    }
    while (pending_head < pending_list.size()) {
        int v = pending_list[pending_head++]; char want = pending[v];
        if (assignment[v]) {
            if (assignment[v] != want) return false;
            continue;
        }
        if (!assign(v, want == 1, depth)) return false;
        if (conflict_flag) return false;
    }
    return true;
}

inline int Formula::pure_literal_assign(int depth) {
    int np = 0;
    int v = 1;
    while (v <= n_vars) {
        int w = v >> 6;
        uint64_t bits = pure_bits[w] & (~0ULL << (v & 63));
        if (!bits) { v = (w + 1) << 6; continue; }
        int cur = (w << 6) + __builtin_ctzll(bits);
        if (cur > n_vars) break;
        v = cur + 1;
        pure_clear(cur);
        if (assignment[cur]) continue;
        int p = pos_count[cur], n = neg_count[cur];
        if (p > 0 && n == 0)      { if (!assign(cur, true,  depth)) return -1; np++; }
        else if (n > 0 && p == 0) { if (!assign(cur, false, depth)) return -1; np++; }
    }
    return np;
}

inline int Formula::fill_neighbors_d1(int var, int* out) const {
    int cnt = 0;
    auto scan = [&](int cid) {
        if (!is_active(cid)) return;
        const auto& cl = clauses[cid]; int sz = cl.current_size;
        bool in = false;
        for (int j = 0; j < sz; ++j) if (iabs(cl.lits[j]) == var) { in = true; break; }
        if (!in) return;
        for (int j = 0; j < sz; ++j) {
            int v = iabs(cl.lits[j]);
            if (v != var && !assignment[v] && !neigh_visited[v]) { neigh_visited[v] = 1; out[cnt++] = v; }
        }
    };
    for (int i = occ_start[var]; i < occ_start[var + 1]; ++i) scan(occ_data[i]);
    for (int cid : dyn_occ[var]) scan(cid);
    for (int i = 0; i < cnt; ++i) neigh_visited[out[i]] = 0;
    return cnt;
}

inline int Formula::fill_neighbors_d2(int var, int* out) const {
    int c1 = fill_neighbors_d1(var, neigh_d1_buffer.data()); if (!c1) return 0;
    for (int i = 0; i < c1; ++i) neigh_visited[neigh_d1_buffer[i]] = 1;
    neigh_visited[var] = 1;
    int c2 = 0;
    for (int i = 0; i < c1; ++i) {
        int v1 = neigh_d1_buffer[i];
        for (int j = occ_start[v1]; j < occ_start[v1 + 1]; ++j) {
            int cid = occ_data[j]; if (!is_active(cid)) continue;
            const auto& cl = clauses[cid]; int sz = cl.current_size;
            bool in = false; for (int k = 0; k < sz; ++k) if (iabs(cl.lits[k]) == v1) { in = true; break; }
            if (!in) continue;
            for (int k = 0; k < sz; ++k) {
                int v2 = iabs(cl.lits[k]);
                if (!assignment[v2] && !neigh_visited[v2]) { neigh_visited[v2] = 2; out[c2++] = v2; }
            }
        }
    }
    for (int i = 0; i < c1; ++i) neigh_visited[neigh_d1_buffer[i]] = 0;
    neigh_visited[var] = 0;
    for (int i = 0; i < c2; ++i) neigh_visited[out[i]] = 0;
    return c2;
}

inline bool Formula::verify_model(const std::vector<std::vector<int>>& orig_clauses) const {
    for (const auto& cl : orig_clauses) {
        bool sat = false;
        for (int lit : cl) {
            int v = iabs(lit);
            if (v > n_vars) continue;
            if ((lit > 0 && assignment[v] == 1) || (lit < 0 && assignment[v] == 2)) { sat = true; break; }
        }
        if (!sat) {
            std::cerr << "[VERIFY_MODEL] FAILED on clause:";
            for (int lit : cl) std::cerr << " " << lit;
            std::cerr << "\n";
            std::abort();
        }
    }
    return true;
}