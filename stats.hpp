#pragma once
// stats.hpp — Hist2D, DistSummary, CascadeStats, Stats.
// Статистика: среднее и геометрическое среднее E[log2 V] + SE + медианы.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

struct Hist2D {
    int rows = 0, stride = 0;
    std::vector<uint64_t> d;
    void init(int r, int s) { rows = r; stride = s; d.assign((size_t)r * s, 0ULL); }
    void reshape(int r, int s) {
        if (r <= rows && s <= stride) return;
        int nr = std::max(r, rows), ns = std::max(s, stride);
        std::vector<uint64_t> nd((size_t)nr * ns, 0ULL);
        for (int i = 0; i < rows; ++i)
            for (int j = 0; j < stride; ++j) nd[(size_t)i * ns + j] = d[(size_t)i * stride + j];
        d.swap(nd); rows = nr; stride = ns;
    }
    inline void add(int r, int c) {
        if (!rows || !stride) return;
        if (r >= rows) r = rows - 1; 
        if (r < 0) r = 0;
        if (c >= stride) c = stride - 1; 
        if (c < 0) c = 0;
        d[(size_t)r * stride + c]++;
    }
    uint64_t row_total(int r) const {
        uint64_t t = 0; for (int j = 0; j < stride; ++j) t += d[(size_t)r * stride + j]; return t;
    }
    void merge(const Hist2D& o) {
        if (!o.rows || !o.stride) return;
        reshape(o.rows, o.stride);
        for (int i = 0; i < o.rows; ++i)
            for (int j = 0; j < o.stride; ++j) d[(size_t)i * stride + j] += o.d[(size_t)i * o.stride + j];
    }
    std::vector<uint64_t> col_sums() const {
        std::vector<uint64_t> v(stride, 0ULL);
        for (int i = 0; i < rows; ++i)
            for (int j = 0; j < stride; ++j) v[j] += d[(size_t)i * stride + j];
        return v;
    }
};

struct DistSummary {
    uint64_t count = 0; double mean = 0, sd = 0; int mode = 0, maxv = 0;
    int p10 = 0, p25 = 0, p50 = 0, p75 = 0, p90 = 0, p95 = 0, p99 = 0, p999 = 0;
};

static inline DistSummary summarize(const uint64_t* h, int n) {
    DistSummary s; uint64_t total = 0, best = 0; long double sum = 0, sum2 = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t c = h[i]; if (!c) continue;
        total += c; sum += (long double)i * c; sum2 += (long double)i * i * c;
        if (c > best) { best = c; s.mode = i; } s.maxv = i;
    }
    s.count = total; if (!total) return s;
    long double m = sum / total; s.mean = (double)m;
    long double var = sum2 / total - m * m; if (var < 0) var = 0;
    s.sd = (double)std::sqrt((double)var);
    const long double ps[8] = {0.10L,0.25L,0.50L,0.75L,0.90L,0.95L,0.99L,0.999L};
    int out[8]; for (int k = 0; k < 8; ++k) out[k] = s.maxv;
    int pi = 0; uint64_t cum = 0;
    for (int i = 0; i < n && pi < 8; ++i) {
        cum += h[i];
        while (pi < 8 && (long double)cum >= ps[pi] * total) { out[pi] = i; ++pi; }
    }
    s.p10 = out[0]; s.p25 = out[1]; s.p50 = out[2]; s.p75 = out[3];
    s.p90 = out[4]; s.p95 = out[5]; s.p99 = out[6]; s.p999 = out[7];
    return s;
}

static inline void merge_vec(std::vector<uint64_t>& a, const std::vector<uint64_t>& b) {
    if (a.size() < b.size()) a.resize(b.size(), 0ULL);
    for (size_t i = 0; i < b.size(); ++i) a[i] += b[i];
}

struct CascadeStats {
    enum Kind { K_CONFLICT = 0, K_LEAF = 1, K_BRANCH = 2, K_TRUNC = 3, K_NKINDS = 4 };
    bool enabled = false; int max_depth = 128, stride = 0;
    Hist2D up, up1, up2, up1c, up1b, node, bran, conf, aconf;
    std::vector<uint64_t> n_entry, n_kind, ortho_depth;
    std::vector<std::vector<uint64_t>> n_kind_depth;
    double kraft_conf = 0, kraft_all = 0;
    long long assign_fail = 0, local_d1 = 0, local_d2 = 0, pure_assigned = 0;

    void init(int n_vars, int md) {
        enabled = true; max_depth = md; stride = n_vars + 1; int r = md + 1;
        up.init(r, stride); up1.init(r, stride); up2.init(r, stride);
        up1c.init(r, stride); up1b.init(r, stride);
        node.init(r, stride); bran.init(r, stride); conf.init(r, stride); aconf.init(r, stride);
        n_entry.assign(r, 0ULL); n_kind.assign(K_NKINDS, 0ULL); ortho_depth.assign(r, 0ULL);
        n_kind_depth.assign(K_NKINDS, std::vector<uint64_t>(r, 0ULL));
        kraft_conf = kraft_all = 0;
        assign_fail = local_d1 = local_d2 = pure_assigned = 0;
    }
    inline int db(int d) const { return d < max_depth ? d : max_depth; }
    inline void rec_entry(int d) { if (enabled) n_entry[db(d)]++; }
    inline void rec_ortho(int d) { if (enabled) ortho_depth[db(d)]++; }
    inline void rec_up(int d, int len, int ph) {
        if (!enabled) return;
        int b = db(d); up.add(b, len);
        if (ph == 1) up1.add(b, len); else up2.add(b, len);
    }
    inline void rec_node(int d, int forced, int kind, int up1_len, int a_tot) {
        if (!enabled) return; 
        int b = db(d);
        node.add(b, forced); n_kind[kind]++; n_kind_depth[kind][b]++;
        if (kind == K_BRANCH) { bran.add(b, forced); up1b.add(b, up1_len); }
        else if (kind == K_CONFLICT) {
            conf.add(b, forced); up1c.add(b, up1_len); aconf.add(b, a_tot);
            kraft_conf += std::ldexp(1.0, -d); kraft_all += std::ldexp(1.0, -d);
        } else if (kind == K_LEAF) kraft_all += std::ldexp(1.0, -d);
    }
    inline void rec_assign_fail(int cd) { if (enabled) { assign_fail++; kraft_all += std::ldexp(1.0, -cd); } }
    void merge(const CascadeStats& o) {
        if (!o.enabled) return;
        if (!enabled) { enabled = true; max_depth = o.max_depth; stride = o.stride; }
        up.merge(o.up); up1.merge(o.up1); up2.merge(o.up2);
        up1c.merge(o.up1c); up1b.merge(o.up1b);
        node.merge(o.node); bran.merge(o.bran); conf.merge(o.conf); aconf.merge(o.aconf);
        merge_vec(n_entry, o.n_entry); merge_vec(n_kind, o.n_kind); merge_vec(ortho_depth, o.ortho_depth);
        if (n_kind_depth.size() < o.n_kind_depth.size()) n_kind_depth.resize(o.n_kind_depth.size());
        for (size_t k = 0; k < o.n_kind_depth.size(); ++k) merge_vec(n_kind_depth[k], o.n_kind_depth[k]);
        kraft_conf += o.kraft_conf; kraft_all += o.kraft_all;
        assign_fail += o.assign_fail; local_d1 += o.local_d1; local_d2 += o.local_d2;
        pure_assigned += o.pure_assigned;
    }
};

struct Stats {
    long long n = 0, n_sat = 0, n_unsat = 0, n_trunc = 0;
    long long sum_V = 0, sum_V_sat = 0, sum_V_unsat = 0;
    double  sum_log2V = 0, sum_log2V_sat = 0, sum_log2V_unsat = 0;
    double  sum_log2V_sq = 0;               // для SE
    int N = 0, N_min = std::numeric_limits<int>::max(), N_max = 0, max_dmax = 0;
    long long up_conflicts = 0, empty_sat = 0, total_nodes = 0;
    long long o_trig = 0, o_cl = 0, o_un = 0, o_dd = 0, o_ta = 0, o_at = 0;
    long long o_dynconf = 0, o_guard = 0, dyn_max = 0, dyn_anom = 0, clamp = 0;
    double total_time = 0;
    std::vector<long long> V_log;           // для медиан
    CascadeStats agg_all, agg_sat, agg_unsat;

    void add(long long V, int nv, int sf, long long upc, long long es, int dm,
             long long nodes, double sec, const CascadeStats* cs,
             const std::vector<long long>& ortho_stats,
             long long f_dyn_max, long long f_dyn_anom, long long f_clamp) {
        n++; N = nv; N_min = std::min(N_min, nv); N_max = std::max(N_max, nv);
        sum_V += V; up_conflicts += upc; empty_sat += es;
        total_nodes += nodes; total_time += sec;
        if (dm > max_dmax) max_dmax = dm;
        V_log.push_back(V);
        if (V > 0) {
            double lg = std::log2((double)V);
            sum_log2V += lg; sum_log2V_sq += lg * lg;
        }
        if (sf == 1) { n_sat++; sum_V_sat += V; if (V > 0) sum_log2V_sat += std::log2((double)V); }
        else if (sf == 0) { n_unsat++; sum_V_unsat += V; if (V > 0) sum_log2V_unsat += std::log2((double)V); }
        else n_trunc++;
        o_trig += ortho_stats[0]; o_cl += ortho_stats[1]; o_un += ortho_stats[2];
        o_dd += ortho_stats[3]; o_ta += ortho_stats[4]; o_at += ortho_stats[5];
        o_dynconf += ortho_stats[6]; o_guard += ortho_stats[7];
        dyn_max = std::max(dyn_max, f_dyn_max); dyn_anom += f_dyn_anom; clamp += f_clamp;
        if (cs && cs->enabled) {
            agg_all.merge(*cs);
            if (sf == 1) agg_sat.merge(*cs); else if (sf == 0) agg_unsat.merge(*cs);
        }
    }

    double avg_V() const { return n ? (double)sum_V / n : 0.0; }
    double avg_V_sat() const { return n_sat ? (double)sum_V_sat / n_sat : 0.0; }
    double avg_V_unsat() const { return n_unsat ? (double)sum_V_unsat / n_unsat : 0.0; }
    double mean_log2_V() const { return n ? sum_log2V / n : 0.0; }
    double se_log2_V() const {
        if (n < 2) return 0.0;
        double m = mean_log2_V();
        double var = sum_log2V_sq / n - m * m;
        if (var < 0) var = 0;
        return std::sqrt(var / (n - 1));
    }
    int p50_V() const {
        if (V_log.empty()) return 0;
        auto v = V_log; std::sort(v.begin(), v.end());
        return (int)v[v.size() / 2];
    }
    double gamma() const {
        double v = avg_V();
        return (v > 0 && N > 0) ? std::log2(v) / N : 0.0;
    }
    // Геометрическая гамма: exp(mean(log2 V))^{1/N}
    double gamma_geom() const {
        double lg = mean_log2_V();
        return N > 0 ? lg / N : 0.0;
    }
    double gamma_sat()   const { double v = avg_V_sat();   return (v > 0 && N > 0) ? std::log2(v) / N : 0.0; }
    double gamma_unsat() const { double v = avg_V_unsat(); return (v > 0 && N > 0) ? std::log2(v) / N : 0.0; }
};