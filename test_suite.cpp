// test_suite.cpp — автономный набор юнит- и фазз-тестов.
// Проверяет: SAT/UNSAT совпадает с brute-force; verify_model; чистое состояние после
// UNSAT/TRUNC-возврата dpll(); целостность корзин; согласованность unit-list;
// 5 режимов (K ∈ {0,2,5,n}, ortho ∈ {false,true}).
//
// ВАЖНО: после SAT-возврата Formula НАМЕРЕННО сохраняет назначения (модель для
// verify_model и внешнего потребителя). Поэтому инварианты «n_assigned == 0»,
// «history.size() == 0», «n_active_clauses == m» проверяются ТОЛЬКО для UNSAT/TRUNC.

#include "formula.hpp"
#include "solver.hpp"
#include "stats.hpp"

#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>

// ============ Генератор ============
static std::vector<std::vector<int>> gen_3cnf(int n, double alpha, std::mt19937& rng) {
    int m = (int)std::lround(alpha * n);
    std::vector<std::vector<int>> cls;
    cls.reserve(m);
    std::uniform_int_distribution<int> dv(1, n);
    std::uniform_int_distribution<int> ds(0, 1);
    for (int i = 0; i < m; ++i) {
        std::vector<int> c; c.reserve(3);
        while ((int)c.size() < 3) {
            int v = dv(rng);
            bool dup = false;
            for (int x : c) if (iabs(x) == v) { dup = true; break; }
            if (dup) continue;
            c.push_back(ds(rng) ? v : -v);
        }
        cls.push_back(c);
    }
    return cls;
}

// ============ Brute-force ============
static bool brute_sat(int n, const std::vector<std::vector<int>>& cls) {
    for (uint64_t mask = 0; mask < (1ULL << n); ++mask) {
        bool ok = true;
        for (const auto& c : cls) {
            bool s = false;
            for (int lit : c) {
                int v = iabs(lit);
                bool val = (mask >> (v - 1)) & 1ULL;
                if ((lit > 0) == val) { s = true; break; }
            }
            if (!s) { ok = false; break; }
        }
        if (ok) return true;
    }
    return false;
}

// ============ Проверка целостности корзин ============
static void check_buckets_integrity(const Formula& f) {
    std::vector<char> seen(f.n_vars + 1, 0);
    int cnt = 0;
    for (int b = 0; b < f.bucket_cap; ++b) {
        for (int v = f.bucket_head[b]; v != -1; v = f.b_next[v]) {
            assert(!seen[v]);
            seen[v] = 1; cnt++;
            assert(!f.assignment[v]);
            assert(f.current_bucket_idx[v] == b);
            if (f.b_prev[v] != -1) assert(f.b_next[f.b_prev[v]] == v);
            else                   assert(f.bucket_head[b] == v);
        }
    }
    int free_vars = 0;
    for (int v = 1; v <= f.n_vars; ++v) if (!f.assignment[v]) free_vars++;
    assert(cnt == free_vars && "bucket count != free vars");
    (void)cnt; (void)free_vars;
}

// ============ Проверка unit-list ============
// unit-list — двусвязный индекс, содержащий записи и для неактивных исходных unit-клозов.
// unit_count == 0 после отката — НЕВЕРНО. Правильные проверки:
//   1) двусвязный список консистентен;
//   2) cnt == f.unit_count;
//   3) все АКТИВНЫЕ единичные клозы присутствуют в списке;
//   4) после полного отката все исходные единичные клозы активны.
static void check_unit_list(const Formula& f,
                            const std::vector<std::vector<int>>& orig_cls) {
    int cnt = 0;
    for (int cid = f.unit_head; cid != -1; cid = f.unit_next[cid]) {
        if (f.unit_prev[cid] != -1)
            assert(f.unit_next[f.unit_prev[cid]] == cid);
        else
            assert(f.unit_head == cid);
        if (f.unit_next[cid] != -1)
            assert(f.unit_prev[f.unit_next[cid]] == cid);
        cnt++;
        assert(cnt <= (int)f.clauses.size() + 16);
    }
    assert(cnt == f.unit_count);

    std::vector<char> in_list(f.clauses.size(), 0);
    for (int cid = f.unit_head; cid != -1; cid = f.unit_next[cid])
        in_list[cid] = 1;
    for (int cid = 0; cid < (int)f.clauses.size(); ++cid) {
        if (!f.is_active(cid)) continue;
        if (f.clauses[cid].current_size == 1)
            assert(in_list[cid] && "активный unit-клоз отсутствует в unit-list");
    }

    int orig_units = 0;
    for (const auto& c : orig_cls) if (c.size() == 1) orig_units++;
    int active_units = 0;
    for (int cid = 0; cid < f.n_static_clauses; ++cid)
        if (f.is_active(cid) && f.clauses[cid].current_size == 1) active_units++;
    assert(active_units == orig_units && "не все исходные unit-клозы активны после отката");
}

// ============ Инварианты «чистого отката» ============
// Применимы ТОЛЬКО после UNSAT или TRUNC: при SAT назначения сохраняются.
static void check_clean_rollback(const Formula& f,
                                 const std::vector<std::vector<int>>& cls) {
    assert(f.n_assigned == 0  && "n_assigned != 0 after UNSAT/TRUNC");
    assert(f.history.size() == 0 && "history not empty after UNSAT/TRUNC");
    assert(f.n_active_clauses == (int)cls.size() && "active clauses != m after UNSAT/TRUNC");
    check_unit_list(f, cls);
    check_buckets_integrity(f);
}

// ============ Один прогон ============
struct RunResult { bool ok; bool sat; };

static RunResult run_one(int n, const std::vector<std::vector<int>>& cls,
                         int la_topk, bool ortho, long long w_mult) {
    Formula f(n, cls, /*heur=*/0, w_mult);
    f.ortho_maxk = 3;
    BranchCounter bc(/*d1*/1.0, /*max_branch*/1000000000LL, w_mult);
    bc.la_topk = la_topk;
    bc.ortho_enabled = ortho;
    bc.init_var_hits(n);

    auto s = bc.dpll(f);

    if (!s.has_value()) {
        // TRUNC — состояние должно быть чистым
        check_clean_rollback(f, cls);
        return {true, false};
    }
    if (*s) {
        // SAT — назначения сохранены (модель). Проверяем верификатором.
        if (!f.verify_model(cls)) {
            std::cerr << "[TEST] verify_model FAILED\n";
            return {false, true};
        }
        return {true, true};
    }
    // UNSAT — состояние должно быть чистым
    check_clean_rollback(f, cls);
    return {true, false};
}

// ============ Тест матрицы ============
static int test_matrix() {
    const int Ns[] = {8, 12, 16};
    const double As[] = {3.5, 4.26, 5.0};
    const int NUM_PER = 300;
    std::mt19937 rng(12345);
    long long total = 0, fails = 0;

    for (int n : Ns) {
        for (double alpha : As) {
            for (int t = 0; t < NUM_PER; ++t) {
                auto cls = gen_3cnf(n, alpha, rng);
                bool expected = brute_sat(n, cls);

                struct Mode { int K; bool ortho; const char* name; };
                Mode modes[] = {
                    {0, false, "K=0,ortho=0"},
                    {2, false, "K=2,ortho=0"},
                    {5, false, "K=5,ortho=0"},
                    {n, false, "K=n,ortho=0"},
                    {0, true,  "K=0,ortho=1"},
                };
                bool all_ok = true;
                for (auto& m : modes) {
                    long long wm = (m.K > 0) ? 160 : 129;
                    auto r = run_one(n, cls, m.K, m.ortho, wm);
                    if (!r.ok || r.sat != expected) {
                        std::cerr << "MISMATCH n=" << n << " alpha=" << alpha
                                  << " t=" << t << " [" << m.name << "]"
                                  << " got=" << r.sat
                                  << " expected=" << expected << "\n";
                        all_ok = false;
                    }
                }
                if (!all_ok) fails++;
                total++;
                if ((total % 100) == 0)
                    std::cout << "  progress: " << total << " formulas, fails=" << fails << "\n";
            }
        }
    }
    std::cout << "\n[test_matrix] total=" << total << " fails=" << fails << "\n";
    return fails == 0 ? 0 : 1;
}

// ============ Юнит-тесты ============
static void test_trivial() {
    // (x1) & (~x1) → UNSAT
    {
        std::vector<std::vector<int>> cls = {{1}, {-1}};
        Formula f(1, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && !*s);
        check_clean_rollback(f, cls);
    }
    // (x1) & (x2) → SAT
    {
        std::vector<std::vector<int>> cls = {{1}, {2}};
        Formula f(2, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && *s);
        assert(f.n_assigned > 0);       // модель непустая
        assert(f.verify_model(cls));    // модель выполняет все клозы
    }
    // Пустая формула → SAT
    {
        std::vector<std::vector<int>> cls;
        Formula f(3, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && *s);
        assert(f.n_assigned == 0);      // ничего не назначалось
        assert(f.history.size() == 0);
    }
    // (x1 ∨ x2) & (~x1) & (~x2) → UNSAT
    {
        std::vector<std::vector<int>> cls = {{1,2},{-1},{-2}};
        Formula f(2, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && !*s);
        check_clean_rollback(f, cls);
    }
    // (x1) & (~x1 ∨ x2) & (~x2) → UNSAT (цепочка UP)
    {
        std::vector<std::vector<int>> cls = {{1},{-1,2},{-2}};
        Formula f(2, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && !*s);
        check_clean_rollback(f, cls);
    }
    // (x1 ∨ x2) & (~x1 ∨ x2) & (x1 ∨ ~x2) → SAT
    {
        std::vector<std::vector<int>> cls = {{1,2},{-1,2},{1,-2}};
        Formula f(2, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && *s);
        assert(f.verify_model(cls));
    }
    // (x1 ∨ x2) & (~x1 ∨ x2) & (x1 ∨ ~x2) & (~x1 ∨ ~x2) → UNSAT
    {
        std::vector<std::vector<int>> cls = {{1,2},{-1,2},{1,-2},{-1,-2}};
        Formula f(2, cls);
        BranchCounter bc(1.0, 1000, 129);
        auto s = bc.dpll(f);
        assert(s.has_value() && !*s);
        check_clean_rollback(f, cls);
    }
    std::cout << "[test_trivial] OK\n";
}

// ============ Тест инварианта корзин после откатов ============
static void test_bucket_rollback() {
    std::mt19937 rng(7);
    int truncated = 0, unsat = 0, sat = 0;
    for (int it = 0; it < 50; ++it) {
        auto cls = gen_3cnf(10, 4.26, rng);
        Formula f(10, cls);
        BranchCounter bc(1.0, 10000, 129);
        bc.max_branch = 50;  // принудительный TRUNC
        auto s = bc.dpll(f);

        if (!s.has_value()) {
            // TRUNC — чистый откат
            truncated++;
            check_clean_rollback(f, cls);
        } else if (!*s) {
            // UNSAT — чистый откат
            unsat++;
            check_clean_rollback(f, cls);
        } else {
            // SAT — модель сохранена, проверяем верификатором
            sat++;
            assert(f.verify_model(cls));
        }
    }
    std::cout << "[test_bucket_rollback] OK (trunc=" << truncated
              << " unsat=" << unsat << " sat=" << sat << ")\n";
}

// ============ Тест lookahead (K>0) ============
static void test_lookahead_small() {
    std::mt19937 rng(99);
    int checked = 0;
    for (int t = 0; t < 40; ++t) {
        auto cls = gen_3cnf(10, 4.26, rng);
        bool expected = brute_sat(10, cls);
        auto r = run_one(10, cls, /*la_topk=*/3, /*ortho=*/false, /*w_mult=*/160);
        assert(r.ok && r.sat == expected);
        checked++;
    }
    std::cout << "[test_lookahead_small] OK (" << checked << ")\n";
}

// ============ Тест ortho ============
static void test_ortho_small() {
    std::mt19937 rng(101);
    int checked = 0;
    for (int t = 0; t < 40; ++t) {
        auto cls = gen_3cnf(10, 4.26, rng);
        bool expected = brute_sat(10, cls);
        auto r = run_one(10, cls, /*la_topk=*/0, /*ortho=*/true, /*w_mult=*/129);
        assert(r.ok && r.sat == expected);
        checked++;
    }
    std::cout << "[test_ortho_small] OK (" << checked << ")\n";
}

int main() {
    test_trivial();
    test_bucket_rollback();
    test_lookahead_small();
    test_ortho_small();
    int rc = test_matrix();
    return rc;
}