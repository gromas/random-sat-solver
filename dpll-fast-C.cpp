// dpll-fast-C.cpp
// DPLL + bounded cofactor orthogonalization (2-SAT solver removed)
//
// Отличия от dpll-fast-B.cpp:
//   [1] Удалён solve_2sat / is_12cnf / is_12cnf_with_2 и счётчики 2sat_*
//   [2] Стековый пул динамических клозов (dyn_active / dyn_occ), CSR не перестраивается
//   [3] Сбор кофакторов var, выбор короткого первым, разворот ¬cof в КНФ перед 2-й веткой
//   [4] bucket_cap расширен на DYN_SLACK (динамические клозы ломают static-degree bound)
//   [5] Дедуп литералов / клозов произведения / против активных клозов
//
// ЗВУКОБЕЗОПАСНОСТЬ: ¬cof добавляется ТОЛЬКО если первая ветка вернула false
// (доказанный UNSAT). Тогда cof ∧ R UNSAT => R |= ¬cof, т.е. клозы имплицированы.

#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <sstream>
#include <cmath>
#include <algorithm>
#include <chrono>
#include <filesystem>
#include <optional>
#include <iomanip>
#include <cstdint>
#include <limits>
#include <cassert>

namespace fs = std::filesystem;

inline int iabs(int x) { int mask = x >> 31; return (x ^ mask) - mask; }

// ==================== ГИСТОГРАММЫ ====================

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
        if (r >= rows) r = rows - 1; if (r < 0) r = 0;
        if (c >= stride) c = stride - 1; if (c < 0) c = 0;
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
    int p10=0,p25=0,p50=0,p75=0,p90=0,p95=0,p99=0,p999=0;
};

static DistSummary summarize(const uint64_t* h, int n) {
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
    s.p10=out[0]; s.p25=out[1]; s.p50=out[2]; s.p75=out[3];
    s.p90=out[4]; s.p95=out[5]; s.p99=out[6]; s.p999=out[7];
    return s;
}

static inline void merge_vec(std::vector<uint64_t>& a, const std::vector<uint64_t>& b) {
    if (a.size() < b.size()) a.resize(b.size(), 0ULL);
    for (size_t i = 0; i < b.size(); ++i) a[i] += b[i];
}

struct CascadeStats {
    enum Kind { K_CONFLICT=0, K_LEAF=1, K_BRANCH=2, K_TRUNC=3, K_NKINDS=4 };
    bool enabled = false; int max_depth = 128, stride = 0;
    Hist2D up, up1, up2, up1c, up1b, node, bran, conf, aconf;
    std::vector<uint64_t> n_entry, n_kind, ortho_depth;
    std::vector<std::vector<uint64_t>> n_kind_depth;
    double kraft_conf = 0, kraft_all = 0;
    long long assign_fail = 0, local_d1 = 0, local_d2 = 0, pure_assigned = 0;

    void init(int n_vars, int md) {
        enabled = true; max_depth = md; stride = n_vars + 1; int r = md + 1;
        up.init(r,stride); up1.init(r,stride); up2.init(r,stride);
        up1c.init(r,stride); up1b.init(r,stride);
        node.init(r,stride); bran.init(r,stride); conf.init(r,stride); aconf.init(r,stride);
        n_entry.assign(r,0ULL); n_kind.assign(K_NKINDS,0ULL); ortho_depth.assign(r,0ULL);
        n_kind_depth.assign(K_NKINDS, std::vector<uint64_t>(r,0ULL));
        kraft_conf = kraft_all = 0; assign_fail = local_d1 = local_d2 = pure_assigned = 0;
    }
    inline int db(int d) const { return d < max_depth ? d : max_depth; }
    inline void rec_entry(int d) { if (enabled) n_entry[db(d)]++; }
    inline void rec_ortho(int d) { if (enabled) ortho_depth[db(d)]++; }
    inline void rec_up(int d, int len, int ph) {
        if (!enabled) return; int b = db(d); up.add(b,len);
        if (ph == 1) up1.add(b,len); else up2.add(b,len);
    }
    inline void rec_node(int d, int forced, int kind, int up1_len, int a_tot) {
        if (!enabled) return; int b = db(d);
        node.add(b,forced); n_kind[kind]++; n_kind_depth[kind][b]++;
        if (kind == K_BRANCH) { bran.add(b,forced); up1b.add(b,up1_len); }
        else if (kind == K_CONFLICT) {
            conf.add(b,forced); up1c.add(b,up1_len); aconf.add(b,a_tot);
            kraft_conf += std::ldexp(1.0,-d); kraft_all += std::ldexp(1.0,-d);
        } else if (kind == K_LEAF) kraft_all += std::ldexp(1.0,-d);
    }
    inline void rec_assign_fail(int cd) { if (enabled) { assign_fail++; kraft_all += std::ldexp(1.0,-cd); } }
    void merge(const CascadeStats& o) {
        if (!o.enabled) return;
        if (!enabled) { enabled = true; max_depth = o.max_depth; stride = o.stride; }
        up.merge(o.up); up1.merge(o.up1); up2.merge(o.up2); up1c.merge(o.up1c); up1b.merge(o.up1b);
        node.merge(o.node); bran.merge(o.bran); conf.merge(o.conf); aconf.merge(o.aconf);
        merge_vec(n_entry,o.n_entry); merge_vec(n_kind,o.n_kind); merge_vec(ortho_depth,o.ortho_depth);
        if (n_kind_depth.size() < o.n_kind_depth.size()) n_kind_depth.resize(o.n_kind_depth.size());
        for (size_t k = 0; k < o.n_kind_depth.size(); ++k) merge_vec(n_kind_depth[k], o.n_kind_depth[k]);
        kraft_conf += o.kraft_conf; kraft_all += o.kraft_all;
        assign_fail += o.assign_fail; local_d1 += o.local_d1; local_d2 += o.local_d2;
        pure_assigned += o.pure_assigned;
    }
};

static const char* kind_name(int k) {
    switch (k) { case CascadeStats::K_CONFLICT: return "conflict";
        case CascadeStats::K_LEAF: return "leaf_sat";
        case CascadeStats::K_BRANCH: return "branch";
        case CascadeStats::K_TRUNC: return "trunc"; default: return "?"; }
}

static void print_dist_table(std::ostream& os, const char* title, const Hist2D& h, int md) {
    if (!h.rows || !h.stride) return;
    bool any = false; for (int r = 0; r < h.rows; ++r) if (h.row_total(r)) { any = true; break; }
    if (!any) return;
    os << "\n--- " << title << " ---\n";
    os << std::setw(7) << "depth" << std::setw(13) << "count" << std::setw(10) << "mean"
       << std::setw(8) << "sd" << std::setw(7) << "mode" << std::setw(7) << "p50"
       << std::setw(7) << "p90" << std::setw(7) << "p95" << std::setw(7) << "p99"
       << std::setw(8) << "p99.9" << std::setw(7) << "max" << "\n";
    for (int r = 0; r < h.rows; ++r) {
        uint64_t t = h.row_total(r); if (!t) continue;
        DistSummary s = summarize(h.d.data() + (size_t)r * h.stride, h.stride);
        std::string lbl = (r >= md) ? (">=" + std::to_string(md)) : std::to_string(r);
        os << std::setw(7) << lbl << std::setw(13) << s.count
           << std::setw(10) << std::setprecision(3) << s.mean
           << std::setw(8) << std::setprecision(2) << s.sd
           << std::setw(7) << s.mode << std::setw(7) << s.p50 << std::setw(7) << s.p90
           << std::setw(7) << s.p95 << std::setw(7) << s.p99 << std::setw(8) << s.p999
           << std::setw(7) << s.maxv << "\n";
    }
    auto all = h.col_sums(); DistSummary s = summarize(all.data(), (int)all.size());
    if (s.count) {
        os << std::setw(7) << "ALL" << std::setw(13) << s.count
           << std::setw(10) << std::setprecision(3) << s.mean
           << std::setw(8) << std::setprecision(2) << s.sd
           << std::setw(7) << s.mode << std::setw(7) << s.p50 << std::setw(7) << s.p90
           << std::setw(7) << s.p95 << std::setw(7) << s.p99 << std::setw(8) << s.p999
           << std::setw(7) << s.maxv << "\n";
    }
    os << std::setprecision(6);
}

static void print_model_block(std::ostream& os, const char* name, const CascadeStats& cs,
                              double gamma, int N, long long ninst) {
    if (!cs.enabled || cs.n_kind_depth.empty()) return;
    const auto& ld = cs.n_kind_depth[CascadeStats::K_CONFLICT];
    DistSummary D = summarize(ld.data(), (int)ld.size());
    auto va=cs.aconf.col_sums(); DistSummary A=summarize(va.data(),(int)va.size());
    auto vb=cs.bran.col_sums();  DistSummary B=summarize(vb.data(),(int)vb.size());
    auto vc=cs.conf.col_sums();  DistSummary C=summarize(vc.data(),(int)vc.size());
    auto v1c=cs.up1c.col_sums(); DistSummary U1c=summarize(v1c.data(),(int)v1c.size());
    auto v1b=cs.up1b.col_sums(); DistSummary U1b=summarize(v1b.data(),(int)v1b.size());
    const double ln2 = std::log(2.0);
    double g_gauss = (N>0) ? (D.mean - 0.5*ln2*D.sd*D.sd)/N : 0.0;
    double kpi = ninst>0 ? cs.kraft_conf/ninst : 0.0;
    double lpi = ninst>0 ? (double)D.count/ninst : 0.0;
    double E2 = lpi>0 ? kpi/lpi : 0.0;
    double g_kraft = (E2>0 && N>0) ? -std::log2(E2)/N : 0.0;
    os << "\n================ МОДЕЛЬ: " << name << " ================\n" << std::setprecision(4);
    os << "  gamma изм.        = " << gamma << "   (gamma*N = " << gamma*N
       << ", 1/gamma = " << (gamma>0?1.0/gamma:0.0) << ")\n";
    os << "  D (глубина листа) : mean=" << D.mean << " sd=" << D.sd << " p50=" << D.p50
       << " p90=" << D.p90 << " p99=" << D.p99 << " max=" << D.maxv << "\n";
    os << "  Kraft conf/inst   = " << kpi << "   Kraft all/inst = "
       << (ninst>0?cs.kraft_all/ninst:0.0) << "   (для UNSAT ~1.0)\n";
    os << "  F_bran (forced)   : mean=" << B.mean << " p50=" << B.p50 << " p90=" << B.p90
       << " p99=" << B.p99 << "\n";
    os << "  F_conf (forced)   : mean=" << C.mean << " p50=" << C.p50 << " p90=" << C.p90
       << " p99=" << C.p99 << "   (conf/bran = " << (B.mean>0?C.mean/B.mean:0.0) << "x)\n";
    os << "  A_leaf (assigned) : mean=" << A.mean << " p50=" << A.p50 << " p90=" << A.p90
       << " max=" << A.maxv << "   (доля от N = " << (N>0?A.mean/N:0.0) << ")\n";
    os << "  UP1@conflict      : mean=" << U1c.mean << " mode=" << U1c.mode
       << " p50=" << U1c.p50 << " p90=" << U1c.p90 << " p99=" << U1c.p99 << "\n";
    os << "  UP1@branch        : mean=" << U1b.mean << " mode=" << U1b.mode
       << " p50=" << U1b.p50 << " p90=" << U1b.p90 << " p99=" << U1b.p99 << "\n";
    os << "  --- проверки ---\n";
    os << "  gamma Крафт (точн)= " << g_kraft << "   (отклонение "
       << (gamma!=0?100.0*(g_kraft-gamma)/gamma:0.0) << "%)\n";
    os << "  gamma Гаусс (2 кум)= " << g_gauss << "   (отклонение "
       << (gamma!=0?100.0*(g_gauss-gamma)/gamma:0.0) << "%)\n";
    os << "  F_bran по путям   = " << (D.mean>0?(A.mean-D.mean-C.mean)/D.mean:0.0)
       << "   (по узлам " << B.mean << ")\n";
    os << "  локальный поиск   : d1=" << cs.local_d1 << " d2=" << cs.local_d2
       << "   assign_fail=" << cs.assign_fail << "   pure_assigned=" << cs.pure_assigned << "\n";
    os << std::setprecision(6);
}

static void dump_depth_csv(std::ostream& os, const char* sn, const char* tn, const Hist2D& h, int md) {
    if (!h.rows || !h.stride) return;
    for (int r = 0; r < h.rows; ++r) {
        if (!h.row_total(r)) continue;
        DistSummary s = summarize(h.d.data() + (size_t)r*h.stride, h.stride);
        os << sn << "," << tn << ","; if (r>=md) os << ">=" << md; else os << r;
        os << "," << s.count << "," << s.mean << "," << s.sd << "," << s.mode
           << "," << s.p10 << "," << s.p25 << "," << s.p50 << "," << s.p75
           << "," << s.p90 << "," << s.p95 << "," << s.p99 << "," << s.p999 << "," << s.maxv << "\n";
    }
    auto all = h.col_sums(); DistSummary s = summarize(all.data(), (int)all.size());
    if (s.count) {
        os << sn << "," << tn << ",ALL," << s.count << "," << s.mean << "," << s.sd << "," << s.mode
           << "," << s.p10 << "," << s.p25 << "," << s.p50 << "," << s.p75 << "," << s.p90
           << "," << s.p95 << "," << s.p99 << "," << s.p999 << "," << s.maxv << "\n";
    }
}

static void dump_hist_csv(std::ostream& os, const char* sn, const char* tn, const Hist2D& h, int md) {
    if (!h.rows || !h.stride) return;
    for (int r = 0; r < h.rows; ++r)
        for (int c = 0; c < h.stride; ++c) {
            uint64_t v = h.d[(size_t)r*h.stride + c]; if (!v) continue;
            os << sn << "," << tn << ","; if (r>=md) os << ">=" << md; else os << r;
            os << "," << c << "," << v << "\n";
        }
}

// ==================== СТРУКТУРЫ ====================

struct UndoOp {
    enum Type : uint8_t { ASSIGN=0, REMOVE_CLAUSE=1, SHORTEN_CLAUSE=2 };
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

// ==================== FORMULA ====================

class Formula {
public:
    int n_vars;
    std::vector<Clause> clauses;
    int n_static_clauses = 0;

    std::vector<int> occ_data, occ_start;
    std::vector<uint64_t> active_bits; int active_words = 0;

    // динамический пул
    std::vector<char> dyn_active;
    std::vector<std::vector<int>> dyn_occ;
    long long dyn_max = 0, dyn_occ_anomaly = 0;

    std::vector<char> assignment; int n_assigned = 0;
    int up_phase = 1, heur_mode = 0; long long w2 = 6;
    bool keep_up2 = false, pure_scan_mode = false, relink_skip = true, legacy_relink = false;

    std::vector<int> d2, d3; std::vector<long long> score; long long w_score = 1000;
    int n_active_clauses = 0, n_active_2cnf = 0, n_active_3cnf = 0;
    std::vector<int> unit_next, unit_prev; int unit_head = -1, unit_count = 0;
    std::vector<int> pos_count, neg_count;

    long long up_cascade_sum = 0, up_cascade_count = 0, up_cascade_max = 0, n_up_iters = 0;
    CascadeStats casc;

    std::vector<char> pending; std::vector<int> pending_epoch; int current_epoch = 0;
    std::vector<int> pending_list; size_t pending_head = 0; bool conflict_flag = false;
    SegHistory history;

    static constexpr int MAX_WEIGHT = 150000;
    static constexpr int DYN_SLACK  = 256;
    int bucket_cap = MAX_WEIGHT, deg_max = 0;
    long long score_clamp = 0;
    std::vector<int> bucket_head, b_next, b_prev, current_bucket_idx;
    int max_current_weight = 0;
    std::vector<int> touched_vars, touched_epoch; int current_touched_epoch = 0;

    std::vector<uint64_t> pure_bits; int pure_words = 0;
    mutable std::vector<char> neigh_visited;
    mutable std::vector<int> neigh_d1_buffer, neigh_d2_buffer;

    Formula(int vars, const std::vector<std::vector<int>>& cl, long long w = 1000,
            int heur = 0, long long w2_ = 6, bool wide = false, bool keep2 = false,
            bool pscan = false, bool rskip = true, bool legacy = false) {
        w_score = w; heur_mode = heur; w2 = w2_;
        keep_up2 = keep2; pure_scan_mode = pscan; relink_skip = rskip; legacy_relink = legacy;
        n_vars = vars; assignment.assign(n_vars + 1, 0); n_assigned = 0;

        clauses.reserve(cl.size() + 64);
        for (size_t i = 0; i < cl.size(); ++i) {
            Clause c; int sz = (int)cl[i].size(); if (sz > 3) sz = 3;
            c.current_size = sz; c.orig_size = sz;
            c.lits[0]=c.lits[1]=c.lits[2]=0;
            for (int j = 0; j < sz; ++j) c.lits[j] = cl[i][j];
            clauses.push_back(c);
        }
        n_static_clauses = (int)clauses.size();
        int nc = n_static_clauses;
        active_words = (nc + 63) / 64; active_bits.assign(active_words, 0);
        for (int cid = 0; cid < nc; ++cid) active_bits[cid>>6] |= (1ULL << (cid & 63));

        occ_start.assign(n_vars + 2, 0);
        for (int cid = 0; cid < nc; ++cid)
            for (int i = 0; i < clauses[cid].current_size; ++i)
                occ_start[iabs(clauses[cid].lits[i]) + 1]++;
        for (int v = 1; v <= n_vars + 1; ++v) occ_start[v] += occ_start[v-1];
        occ_data.resize(occ_start[n_vars + 1]);
        std::vector<int> op = occ_start;
        for (int cid = 0; cid < nc; ++cid)
            for (int i = 0; i < clauses[cid].current_size; ++i)
                occ_data[op[iabs(clauses[cid].lits[i])]++] = cid;

        deg_max = 0;
        for (int v = 1; v <= n_vars; ++v) deg_max = std::max(deg_max, occ_start[v+1]-occ_start[v]);
        if (wide) bucket_cap = MAX_WEIGHT;
        else {
            long long dm = deg_max + DYN_SLACK, cap;
            if (heur_mode == 0) cap = (w2 + 1) * dm + 2; else cap = dm*dm + dm + 2;
            if (cap < 256) cap = 256; if (cap > MAX_WEIGHT) cap = MAX_WEIGHT;
            bucket_cap = (int)cap;
        }

        d2.assign(n_vars+1,0); d3.assign(n_vars+1,0); score.assign(n_vars+1,0);
        pos_count.assign(n_vars+1,0); neg_count.assign(n_vars+1,0);
        pending.assign(n_vars+1,0); pending_epoch.assign(n_vars+1,0);
        pending_list.reserve(n_vars);
        unit_next.assign(nc,-1); unit_prev.assign(nc,-1);
        unit_next.reserve(nc + 4096); unit_prev.reserve(nc + 4096);
        dyn_occ.resize(n_vars + 1);
        neigh_visited.assign(n_vars+1,0);
        neigh_d1_buffer.resize(n_vars+1); neigh_d2_buffer.resize(n_vars+1);
        touched_epoch.assign(n_vars+1,0); touched_vars.reserve(n_vars+1);
        pure_words = (n_vars >> 6) + 1; pure_bits.assign(pure_words, 0ULL);

        for (int cid = 0; cid < nc; ++cid) {
            auto& c = clauses[cid]; n_active_clauses++;
            if (c.current_size == 3) n_active_3cnf++;
            else if (c.current_size == 2) n_active_2cnf++;
            else if (c.current_size == 1) { c.is_unit = true; unit_list_add(cid); }
            if (c.current_size == 2) for (int i=0;i<c.current_size;++i) d2[iabs(c.lits[i])]++;
            else if (c.current_size == 3) for (int i=0;i<c.current_size;++i) d3[iabs(c.lits[i])]++;
            for (int i = 0; i < c.current_size; ++i) {
                int lit = c.lits[i], v = iabs(lit);
                if (lit > 0) pos_count[v]++; else neg_count[v]++;
            }
        }
        for (int v = 1; v <= n_vars; ++v) score[v] = calc_score(v);
        for (int v = 1; v <= n_vars; ++v) pure_upd(v);

        bucket_head.assign(bucket_cap, -1);
        b_next.assign(n_vars+1,-1); b_prev.assign(n_vars+1,-1);
        current_bucket_idx.assign(n_vars+1,0); max_current_weight = 0;
        for (int v = 1; v <= n_vars; ++v) {
            int s = (int)score[v]; int head = bucket_head[s];
            b_next[v] = head; if (head != -1) b_prev[head] = v;
            bucket_head[s] = v; b_prev[v] = -1; current_bucket_idx[v] = s;
            if (s > max_current_weight) max_current_weight = s;
        }
    }

    inline bool is_active(int cid) const {
        if (cid < n_static_clauses) return (active_bits[cid>>6] >> (cid&63)) & 1;
        return dyn_active[cid - n_static_clauses] != 0;
    }
    inline void set_active(int cid, bool v) {
        if (cid < n_static_clauses) {
            uint64_t m = 1ULL << (cid & 63);
            if (v) active_bits[cid>>6] |= m; else active_bits[cid>>6] &= ~m;
        } else dyn_active[cid - n_static_clauses] = v ? 1 : 0;
    }
    inline size_t dyn_size() const { return clauses.size() - n_static_clauses; }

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

    inline void pure_set(int v)   { pure_bits[v>>6] |=  (1ULL << (v&63)); }
    inline void pure_clear(int v) { pure_bits[v>>6] &= ~(1ULL << (v&63)); }
    inline void pure_upd(int v) {
        if (assignment[v]) { pure_clear(v); return; }
        int p = pos_count[v], n = neg_count[v];
        if ((p>0 && n==0) || (n>0 && p==0)) pure_set(v); else pure_clear(v);
    }
    inline void touch_variable(int v) {
        if (assignment[v]) return;
        if (touched_epoch[v] != current_touched_epoch) {
            touched_epoch[v] = current_touched_epoch; touched_vars.push_back(v);
        }
    }
    inline long long calc_score(int v) const {
        long long a = d2[v], b = d3[v];
        long long s = (heur_mode == 0) ? (w2*a + b) : (a*a + b);
        if (s < 0) s = 0;
        if (s >= bucket_cap) { const_cast<Formula*>(this)->score_clamp++; s = bucket_cap - 1; }
        return s;
    }
    inline void inc_d2(int v) { d2[v]++; touch_variable(v); }
    inline void dec_d2(int v) { d2[v]--; touch_variable(v); }
    inline void inc_d3(int v) { d3[v]++; touch_variable(v); }
    inline void dec_d3(int v) { d3[v]--; touch_variable(v); }

    inline void flush_buckets(int depth) {
        (void)depth;
        for (int v : touched_vars) {
            if (assignment[v]) continue;
            pure_upd(v);
            long long ns = calc_score(v); int ob = current_bucket_idx[v];
            if (legacy_relink) {
                int p = b_prev[v], n = b_next[v];
                if (p != -1) b_next[p] = n; else bucket_head[ob] = n;
                if (n != -1) b_prev[n] = p;
            } else {
                if (ob >= 0) {
                    if (relink_skip && ns == ob) { score[v] = ns; continue; }
                    int p = b_prev[v], n = b_next[v];
                    if (p != -1) b_next[p] = n; else bucket_head[ob] = n;
                    if (n != -1) b_prev[n] = p;
                }
            }
            score[v] = ns;
            int head = bucket_head[ns];
            b_next[v] = head; if (head != -1) b_prev[head] = v;
            bucket_head[ns] = v; b_prev[v] = -1; current_bucket_idx[v] = (int)ns;
            if (ns > max_current_weight) max_current_weight = (int)ns;
        }
    }

    inline void enqueue(int var, char val) {
        if (assignment[var]) { if (assignment[var] != val) conflict_flag = true; return; }
        if (pending_epoch[var] == current_epoch) { if (pending[var] != val) conflict_flag = true; return; }
        pending[var] = val; pending_epoch[var] = current_epoch; pending_list.push_back(var);
    }

    // ---------- динамические клозы ----------
    int add_dynamic_clause(const int* lits, int k) {
        int cid = (int)clauses.size();
        Clause c; c.lits[0]=c.lits[1]=c.lits[2]=0;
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

    void pop_dynamic_clauses_to(size_t target, int depth) {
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

    bool has_same_active_clause(const int* lits, int k) const {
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
        for (int i = occ_start[v0]; i < occ_start[v0+1]; ++i) if (chk(occ_data[i])) return true;
        for (int cid : dyn_occ[v0]) if (chk(cid)) return true;
        return false;
    }

    void collect_cofactors(int var, Cofactor& pos, Cofactor& neg, int maxk) const {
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
        for (int i = occ_start[var]; i < occ_start[var+1]; ++i) handle(occ_data[i]);
        for (int cid : dyn_occ[var]) handle(cid);
    }

    // ---------- undo / assign ----------
    void undo_to_marker(size_t marker, int depth) {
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
                    for (int i=0;i<cs;++i){int l=cl.lits[i],v=iabs(l);inc_d3(v);if(l>0)pos_count[v]++;else neg_count[v]++;}
                } else if (cs == 2) { n_active_2cnf++;
                    for (int i=0;i<cs;++i){int l=cl.lits[i],v=iabs(l);inc_d2(v);if(l>0)pos_count[v]++;else neg_count[v]++;}
                } else if (cs == 1) {
                    if (!cl.is_unit) { cl.is_unit = true; unit_list_add(op.id); }
                    int l=cl.lits[0],v=iabs(l); if(l>0)pos_count[v]++;else neg_count[v]++;
                    if (!pure_scan_mode) touch_variable(v);
                }
            } else {
                Clause& cl = clauses[op.id];
                int cur = cl.current_size, old = op.old_size;
                if (op.swap_pos != -1 && op.swap_pos != old-1)
                    std::swap(cl.lits[op.swap_pos], cl.lits[old-1]);
                cl.current_size = old;
                int rl = (op.swap_pos != -1 && op.swap_pos != old-1) ? cl.lits[op.swap_pos] : cl.lits[old-1];
                int vr = iabs(rl);
                if (cur == 2 && old == 3) {
                    n_active_2cnf--; n_active_3cnf++;
                    for (int i=0;i<old;++i){int l=cl.lits[i],v=iabs(l);inc_d3(v);if(v!=vr)dec_d2(v);}
                } else if (cur == 1 && old == 2) {
                    if (cl.is_unit) { unit_list_remove(op.id); cl.is_unit = false; }
                    n_active_2cnf++;
                    for (int i=0;i<old;++i){int l=cl.lits[i],v=iabs(l);inc_d2(v);}
                } else if (cur == 0 && old == 1) {
                    if (!cl.is_unit) { cl.is_unit = true; unit_list_add(op.id); }
                }
                if (rl > 0) pos_count[vr]++; else neg_count[vr]++;
                if (!pure_scan_mode) touch_variable(vr);
            }
        }
        flush_buckets(depth);
    }

    bool assign(int var, bool value, int depth) {
        current_touched_epoch++; touched_vars.clear();
        int ob = current_bucket_idx[var], pb = b_prev[var], nb = b_next[var];
        if (pb != -1) b_next[pb] = nb; else bucket_head[ob] = nb;
        if (nb != -1) b_prev[nb] = pb;
        b_next[var] = b_prev[var] = -1;
        if (!legacy_relink) current_bucket_idx[var] = -1;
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
                    for (int j=0;j<sz;++j){int l=cl.lits[j],v=iabs(l);dec_d3(v);if(l>0)pos_count[v]--;else neg_count[v]--;}
                } else if (sz == 2) { n_active_2cnf--;
                    for (int j=0;j<sz;++j){int l=cl.lits[j],v=iabs(l);dec_d2(v);if(l>0)pos_count[v]--;else neg_count[v]--;}
                } else if (sz == 1) {
                    if (cl.is_unit) { unit_list_remove(cid); cl.is_unit = false; }
                    int l=cl.lits[0],v=iabs(l); if(l>0)pos_count[v]--;else neg_count[v]--;
                    if (!pure_scan_mode) touch_variable(v);
                }
                set_active(cid, false);
                history.push_back({UndoOp::REMOVE_CLAUSE, cid, 0, 0});
            } else {
                int old = sz, rl = cl.lits[pos], vr = iabs(rl);
                if (pos != old-1) std::swap(cl.lits[pos], cl.lits[old-1]);
                if (old == 3) { n_active_3cnf--; n_active_2cnf++;
                    for (int j=0;j<old;++j){int l=cl.lits[j],v=iabs(l);dec_d3(v);if(v!=vr)inc_d2(v);}
                } else if (old == 2) { n_active_2cnf--;
                    for (int j=0;j<old;++j){int l=cl.lits[j],v=iabs(l);dec_d2(v);}
                    if (!cl.is_unit) { cl.is_unit = true; unit_list_add(cid); }
                } else if (old == 1) {
                    if (cl.is_unit) { unit_list_remove(cid); cl.is_unit = false; }
                }
                cl.current_size = old - 1;
                if (rl > 0) pos_count[vr]--; else neg_count[vr]--;
                if (!pure_scan_mode) touch_variable(vr);
                history.push_back({UndoOp::SHORTEN_CLAUSE, cid, pos, old});
                if (cl.current_size == 0) return false;
                if (cl.current_size == 1) { int l = cl.lits[0]; enqueue(iabs(l), (l>0)?1:2); }
            }
            return true;
        };

        for (int i = occ_start[var]; i < occ_start[var+1]; ++i)
            if (!process(occ_data[i])) { flush_buckets(depth); return false; }
        for (int cid : dyn_occ[var])
            if (!process(cid)) { flush_buckets(depth); return false; }
        flush_buckets(depth);
        return true;
    }

    inline void cascade_done(long long len, int depth) {
        up_cascade_sum += len; up_cascade_count++;
        if (len > up_cascade_max) up_cascade_max = len;
        if (casc.enabled) casc.rec_up(depth, (int)len, up_phase);
    }

    bool unit_propagate(int depth) {
        n_up_iters++; long long cl = 0;
        current_epoch++;
        if (current_epoch == 0) { std::fill(pending_epoch.begin(), pending_epoch.end(), 0); current_epoch = 1; }
        pending_list.clear(); pending_head = 0; conflict_flag = false;
        for (int cid = unit_head; cid != -1; cid = unit_next[cid]) {
            const Clause& c = clauses[cid];
            if (!is_active(cid) || !c.is_unit || c.current_size != 1) continue;
            int lit = c.lits[0]; enqueue(iabs(lit), (lit>0)?1:2);
            if (conflict_flag) { cascade_done(cl, depth); return false; }
        }
        while (pending_head < pending_list.size()) {
            int v = pending_list[pending_head++]; char want = pending[v];
            if (assignment[v]) {
                if (assignment[v] != want) { cascade_done(cl, depth); return false; }
                continue;
            }
            if (!assign(v, want == 1, depth)) { cascade_done(cl, depth); return false; }
            cl++;
            if (conflict_flag) { cascade_done(cl, depth); return false; }
        }
        cascade_done(cl, depth); return true;
    }

    int pure_literal_assign(int depth) {
        int np = 0;
        if (pure_scan_mode) {
            for (int v = 1; v <= n_vars; ++v) {
                if (assignment[v]) continue;
                int p = pos_count[v], n = neg_count[v];
                if (p>0 && n==0) { if (!assign(v,true,depth)) return -1; np++; }
                else if (n>0 && p==0) { if (!assign(v,false,depth)) return -1; np++; }
            }
            return np;
        }
        int v = 1;
        while (v <= n_vars) {
            int w = v >> 6;
            uint64_t bits = pure_bits[w] & (~0ULL << (v & 63));
            if (!bits) { v = (w+1) << 6; continue; }
            int cur = (w << 6) + __builtin_ctzll(bits);
            if (cur > n_vars) break;
            v = cur + 1; pure_clear(cur);
            if (assignment[cur]) continue;
            int p = pos_count[cur], n = neg_count[cur];
            if (p>0 && n==0) { if (!assign(cur,true,depth)) return -1; np++; }
            else if (n>0 && p==0) { if (!assign(cur,false,depth)) return -1; np++; }
        }
        return np;
    }

    bool has_active_clauses() const { return n_active_clauses > 0; }

    inline int fill_neighbors_d1(int var, int* out) const {
        int cnt = 0;
        auto scan = [&](int cid) {
            if (!is_active(cid)) return;
            const auto& cl = clauses[cid]; int sz = cl.current_size;
            bool in = false;
            for (int j = 0; j < sz; ++j) if (iabs(cl.lits[j]) == var) { in = true; break; }
            if (!in) return;
            for (int j = 0; j < sz; ++j) {
                int v = iabs(cl.lits[j]);
                if (v != var && !assignment[v] && !neigh_visited[v]) { neigh_visited[v]=1; out[cnt++]=v; }
            }
        };
        for (int i = occ_start[var]; i < occ_start[var+1]; ++i) scan(occ_data[i]);
        for (int cid : dyn_occ[var]) scan(cid);
        for (int i = 0; i < cnt; ++i) neigh_visited[out[i]] = 0;
        return cnt;
    }
};

// ==================== SOLVER ====================

class BranchCounter {
public:
    double d1_ratio, p3; long long w_score, max_branch;
    long long n_branches = 0, up_conflicts = 0, empty_sat = 0;
    long long pick_2cnf = 0, pick_3cnf = 0, pick_fallback = 0;
    long long ortho_triggers = 0, ortho_clauses = 0, ortho_units = 0;
    long long ortho_dedup = 0, ortho_taut = 0, ortho_all_taut = 0, dyn_node_conflicts = 0;
    long long ortho_empty_guard = 0;
    bool ortho_enabled = true; int ortho_maxk = 3;
    int dmax = 0; long long depth_sum = 0, depth_count = 0;
    std::vector<long long> var_hits; int n_vars_hint = 0; long long step_counter = 0;
    std::ofstream* node_log = nullptr;
    long long next_report_branch = 0, report_interval = 10000000LL;
    std::chrono::high_resolution_clock::time_point t_start;

    BranchCounter(double r, double p3_, long long mb, long long w = 1000)
        : d1_ratio(r), p3(p3_), w_score(w), max_branch(mb) {
        t_start = std::chrono::high_resolution_clock::now();
    }
    void init_var_hits(int n) { n_vars_hint = n; var_hits.assign(n+1, 0); }
    void report_progress(int depth) {
        auto now = std::chrono::high_resolution_clock::now();
        std::chrono::duration<double> e = now - t_start; double s = e.count();
        std::cerr << "[PROGRESS] V=" << n_branches << " depth=" << depth << " dmax=" << dmax
                  << " t=" << s << " sec V/sec=" << (long long)(s>0?n_branches/s:0.0) << "\n";
    }
    bool use_d1() {
        if (d1_ratio >= 1.0) return true; if (d1_ratio <= 0.0) return false;
        return (step_counter % 100) < (int)(d1_ratio*100.0+0.5);
    }
    bool use_3cnf_pick() {
        if (p3 <= 0.0) return false; if (p3 >= 1.0) return true;
        return (step_counter % 100) < (int)(p3*100.0+0.5);
    }

    int pick_var_d1(const Formula& f, int last) {
        if (!last) return 0;
        int c = f.fill_neighbors_d1(last, f.neigh_d1_buffer.data()); if (!c) return 0;
        int best = 0, md = -1;
        for (int i = 0; i < c; ++i) { int v = f.neigh_d1_buffer[i]; if (f.d2[v] > md) { md = f.d2[v]; best = v; } }
        return best;
    }
    int pick_var_d2(const Formula& f, int last) {
        if (!last) return 0;
        int c1 = f.fill_neighbors_d1(last, f.neigh_d1_buffer.data()); if (!c1) return 0;
        for (int i=0;i<c1;++i) f.neigh_visited[f.neigh_d1_buffer[i]] = 1;
        f.neigh_visited[last] = 1;
        int c2 = 0;
        for (int i = 0; i < c1; ++i) {
            int v1 = f.neigh_d1_buffer[i];
            for (int j = f.occ_start[v1]; j < f.occ_start[v1+1]; ++j) {
                int cid = f.occ_data[j]; if (!f.is_active(cid)) continue;
                const auto& cl = f.clauses[cid]; int sz = cl.current_size;
                bool in = false; for (int k=0;k<sz;++k) if (iabs(cl.lits[k])==v1) { in=true; break; }
                if (!in) continue;
                for (int k=0;k<sz;++k) {
                    int v2 = iabs(cl.lits[k]);
                    if (!f.assignment[v2] && !f.neigh_visited[v2]) { f.neigh_visited[v2]=2; f.neigh_d2_buffer[c2++]=v2; }
                }
            }
        }
        for (int i=0;i<c1;++i) f.neigh_visited[f.neigh_d1_buffer[i]] = 0;
        f.neigh_visited[last] = 0;
        for (int i=0;i<c2;++i) f.neigh_visited[f.neigh_d2_buffer[i]] = 0;
        if (!c2) return 0;
        int best = 0, md = -1;
        for (int i=0;i<c2;++i) { int v=f.neigh_d2_buffer[i]; if (f.d2[v]>md) { md=f.d2[v]; best=v; } }
        return best;
    }
    int pick_var_global(Formula& f) {
        while (f.max_current_weight >= 0 && f.bucket_head[f.max_current_weight] == -1) f.max_current_weight--;
        if (f.max_current_weight < 0) return 0;
        int best = f.bucket_head[f.max_current_weight], cur = f.b_next[best];
        while (cur != -1) { if (cur < best) best = cur; cur = f.b_next[cur]; }
        return best;
    }
    int pick_var_with_p3(Formula& f) {
        bool want3 = use_3cnf_pick();
        while (f.max_current_weight >= 0 && f.bucket_head[f.max_current_weight] == -1) f.max_current_weight--;
        if (f.max_current_weight < 0) return 0;
        if (!want3) {
            int bv = pick_var_global(f);
            if (bv && f.d2[bv] > 0) { pick_2cnf++; return bv; }
            for (int w = f.max_current_weight-1; w >= 0; --w) {
                if (f.bucket_head[w] == -1) continue;
                int cand = f.bucket_head[w], cur = f.b_next[cand];
                while (cur != -1) { if (cur < cand) cand = cur; cur = f.b_next[cur]; }
                if (f.d2[cand] > 0) { pick_2cnf++; return cand; }
            }
        }
        int v = pick_var_global(f);
        if (v) { if (f.d2[v] == 0) pick_3cnf++; else pick_2cnf++; return v; }
        pick_fallback++; return pick_var_global(f);
    }

    // произведение ¬cof: до 8 клозов длины <=3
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
            if (n == 0) { ortho_empty_guard++; return -1; }  // guard: узел UNSAT
            bool same = false;
            for (int t = 0; t < nout && !same; ++t) {
                if (outlen[t] != n) continue;
                bool eq = true;
                for (int i = 0; i < n && eq; ++i) {
                    bool f = false;
                    for (int j = 0; j < n; ++j) if (out[t][j] == lits[i]) { f = true; break; }
                    if (!f) eq = false;
                }
                same = eq;
            }
            if (same) { ortho_dedup++; continue; }
            for (int i = 0; i < n; ++i) out[nout][i] = lits[i];
            outlen[nout] = n; nout++;
        }
        return nout;
    }

    std::optional<bool> dpll(Formula& f, int last_var = 0, int depth = 0) {
        if (depth > dmax) dmax = depth;
        depth_sum += depth; depth_count++;
        if (f.casc.enabled) f.casc.rec_entry(depth);
        if (n_branches >= next_report_branch) { report_progress(depth); next_report_branch = n_branches + report_interval; }

        size_t marker = f.history.size();
        int a0 = f.n_assigned, up1_len = 0;
        bool had_dyn = f.dyn_size() > 0;

        f.up_phase = 1;
        long long csb = f.up_cascade_sum;
        bool ok1 = f.unit_propagate(depth);
        up1_len = (int)(f.up_cascade_sum - csb);
        if (!ok1) {
            up_conflicts++; if (had_dyn) dyn_node_conflicts++;
            if (f.casc.enabled) f.casc.rec_node(depth, f.n_assigned-a0, CascadeStats::K_CONFLICT, up1_len, f.n_assigned);
            f.undo_to_marker(marker, depth); return false;
        }
        int pl = f.pure_literal_assign(depth);
        if (pl < 0) {
            up_conflicts++; if (had_dyn) dyn_node_conflicts++;
            if (f.casc.enabled) f.casc.rec_node(depth, f.n_assigned-a0, CascadeStats::K_CONFLICT, up1_len, f.n_assigned);
            f.undo_to_marker(marker, depth); return false;
        }
        if (f.casc.enabled) f.casc.pure_assigned += pl;
        if (f.keep_up2) {
            f.up_phase = 2;
            if (!f.unit_propagate(depth)) {
                up_conflicts++; if (had_dyn) dyn_node_conflicts++;
                if (f.casc.enabled) f.casc.rec_node(depth, f.n_assigned-a0, CascadeStats::K_CONFLICT, up1_len, f.n_assigned);
                f.undo_to_marker(marker, depth); return false;
            }
        }

        int forced = f.n_assigned - a0, a_tot = f.n_assigned;
        if (!f.has_active_clauses()) {
            empty_sat++;
            if (f.casc.enabled) f.casc.rec_node(depth, forced, CascadeStats::K_LEAF, up1_len, a_tot);
            return true;
        }
        if (n_branches >= max_branch) {
            if (f.casc.enabled) f.casc.rec_node(depth, forced, CascadeStats::K_TRUNC, up1_len, a_tot);
            return std::nullopt;
        }

        int var = 0; bool try_d1 = use_d1(); step_counter++;
        if (last_var && try_d1) { var = pick_var_d1(f, last_var); if (var && f.casc.enabled) f.casc.local_d1++; }
        if (!var && last_var) { var = pick_var_d2(f, last_var); if (var && f.casc.enabled) f.casc.local_d2++; }
        if (!var) var = pick_var_with_p3(f);
        if (!var) {
            if (f.casc.enabled) f.casc.rec_node(depth, forced, CascadeStats::K_LEAF, up1_len, a_tot);
            return true;
        }
        if (var >= 1 && var <= n_vars_hint) var_hits[var]++;
        if (f.casc.enabled) f.casc.rec_node(depth, forced, CascadeStats::K_BRANCH, up1_len, a_tot);
        n_branches++;
        if (node_log) {
            (*node_log) << "d=" << depth << " BRANCH var=" << var << " d2=" << f.d2[var]
                        << " d3=" << f.d3[var] << " forced=" << forced
                        << " dyn=" << f.dyn_size() << " V_after=" << n_branches << "\n";
        }

        // ---- кофакторы и порядок ветвей ----
        Cofactor cp, cn;
        int chosen = 0;                 // +1: cof_pos (false first), -1: cof_neg (true first)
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
        bool first_val = (chosen == 1) ? false : true;
        bool second_val = !first_val;
        const Cofactor& sel = (chosen == 1) ? cp : cn;

        size_t branch_marker = f.history.size();
        size_t dyn_marker = f.clauses.size();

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
        } else if (f.casc.enabled) f.casc.rec_assign_fail(depth + 1);
        f.undo_to_marker(branch_marker, depth);
        f.pop_dynamic_clauses_to(dyn_marker, depth);

        // ---- ортогонализация: только после доказанного UNSAT первой ветки ----
        bool guard_unsat = false;
        if (chosen != 0) {
            ortho_triggers++;
            if (f.casc.enabled) f.casc.rec_ortho(depth);
            int out[8][3], ol[8];
            int nout = build_neg_cofactor(sel, out, ol);
            if (nout < 0) guard_unsat = true;
            else {
                int added = 0;
                f.current_touched_epoch++; f.touched_vars.clear();
                for (int t = 0; t < nout; ++t) {
                    if (f.has_same_active_clause(out[t], ol[t])) { ortho_dedup++; continue; }
                    f.add_dynamic_clause(out[t], ol[t]);
                    added++; ortho_clauses++; if (ol[t] == 1) ortho_units++;
                }
                if (added == 0) ortho_all_taut++;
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
        } else if (f.casc.enabled) f.casc.rec_assign_fail(depth + 1);
        f.undo_to_marker(branch_marker, depth);
        f.pop_dynamic_clauses_to(dyn_marker, depth);
        f.undo_to_marker(marker, depth);
        return false;
    }
};

// ==================== DIMACS ====================

std::pair<int, std::vector<std::vector<int>>> parse_dimacs(const std::string& path) {
    std::ifstream f(path); int nv = 0; std::vector<std::vector<int>> cs; std::string line;
    while (std::getline(f, line)) {
        if (line.empty() || line[0]=='c' || line[0]=='%') continue;
        if (line[0]=='p') { std::stringstream ss(line); std::string a,b; int m=0; ss>>a>>b>>nv>>m; continue; }
        std::stringstream ss(line); int lit; std::vector<int> ls;
        while (ss >> lit && lit != 0) ls.push_back(lit);
        if (!ls.empty()) cs.push_back(ls);
    }
    return {nv, cs};
}

// ==================== STATS ====================

struct Stats {
    long long n=0,n_sat=0,n_unsat=0,n_trunc=0, sum_V=0,sum_V_sat=0,sum_V_unsat=0;
    int N=0, N_min=std::numeric_limits<int>::max(), N_max=0, max_dmax=0;
    long long up_conflicts=0, empty_sat=0, total_nodes=0;
    long long o_trig=0,o_cl=0,o_un=0,o_dd=0,o_ta=0,o_at=0,o_dynconf=0,o_guard=0;
    long long dyn_max=0, dyn_anom=0, clamp=0;
    double total_time=0;
    CascadeStats agg_all, agg_sat, agg_unsat;

    void add(long long V,int nv,int sf,long long upc,long long es,int dm,long long nodes,double sec,
             const BranchCounter& bc, const Formula& f) {
        n++; N=nv; N_min=std::min(N_min,nv); N_max=std::max(N_max,nv);
        sum_V+=V; up_conflicts+=upc; empty_sat+=es; total_nodes+=nodes; total_time+=sec;
        if (dm>max_dmax) max_dmax=dm;
        o_trig+=bc.ortho_triggers; o_cl+=bc.ortho_clauses; o_un+=bc.ortho_units;
        o_dd+=bc.ortho_dedup; o_ta+=bc.ortho_taut; o_at+=bc.ortho_all_taut;
        o_dynconf+=bc.dyn_node_conflicts; o_guard+=bc.ortho_empty_guard;
        dyn_max=std::max(dyn_max,f.dyn_max); dyn_anom+=f.dyn_occ_anomaly; clamp+=f.score_clamp;
        if (f.casc.enabled) {
            agg_all.merge(f.casc);
            if (sf==1) agg_sat.merge(f.casc); else if (sf==0) agg_unsat.merge(f.casc);
        }
        if (sf==1) { n_sat++; sum_V_sat+=V; } else if (sf==0) { n_unsat++; sum_V_unsat+=V; } else n_trunc++;
    }
    double avg_V() const { return n?(double)sum_V/n:0.0; }
    double avg_V_sat() const { return n_sat?(double)sum_V_sat/n_sat:0.0; }
    double avg_V_unsat() const { return n_unsat?(double)sum_V_unsat/n_unsat:0.0; }
    double gamma() const { double v=avg_V(); return (v>0&&N>0)?std::log2(v)/N:0.0; }
    double gamma_sat() const { double v=avg_V_sat(); return (v>0&&N>0)?std::log2(v)/N:0.0; }
    double gamma_unsat() const { double v=avg_V_unsat(); return (v>0&&N>0)?std::log2(v)/N:0.0; }
};

// ==================== MAIN ====================

int main(int argc, char* argv[]) {
    std::ios_base::sync_with_stdio(false);
    std::cerr.unsetf(std::ios::unitbuf);

    std::string folder, single_file, node_log_path, csv_path, depth_csv_path, hist_csv_path;
    double d1_ratio=1.0, p3=0.0; long long w_score=1000, max_branch=1000000000LL;
    int top_n=5, heur_mode=0, stats_max_depth=128; long long w2=6;
    bool cascade_stats=true, stats_verbose=false;
    bool wide=false, keep2=false, pscan=false, rskip=true, legacy=false;
    bool ortho=true; int ortho_maxk=3;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a=="--d1-ratio"&&i+1<argc) d1_ratio=std::stod(argv[++i]);
        else if (a=="--p3"&&i+1<argc) p3=std::stod(argv[++i]);
        else if (a=="--w"&&i+1<argc) w_score=std::stoll(argv[++i]);
        else if (a=="--max-branch"&&i+1<argc) max_branch=std::stoll(argv[++i]);
        else if (a=="--single"&&i+1<argc) single_file=argv[++i];
        else if (a=="--log-every-node"&&i+1<argc) node_log_path=argv[++i];
        else if (a=="--top-n"&&i+1<argc) top_n=std::stoi(argv[++i]);
        else if (a=="--csv"&&i+1<argc) csv_path=argv[++i];
        else if (a=="--depth-csv"&&i+1<argc) depth_csv_path=argv[++i];
        else if (a=="--hist-csv"&&i+1<argc) hist_csv_path=argv[++i];
        else if (a=="--stats-max-depth"&&i+1<argc) stats_max_depth=std::stoi(argv[++i]);
        else if (a=="--no-cascade-stats") cascade_stats=false;
        else if (a=="--stats-verbose") stats_verbose=true;
        else if (a=="--heur"&&i+1<argc) { std::string h=argv[++i]; heur_mode=(h=="sq"||h=="d2sq")?1:0; }
        else if (a=="--w2"&&i+1<argc) w2=std::stoll(argv[++i]);
        else if (a=="--wide-buckets") wide=true;
        else if (a=="--keep-up2") keep2=true;
        else if (a=="--pure-scan") pscan=true;
        else if (a=="--no-relink-skip") rskip=false;
        else if (a=="--legacy-relink") legacy=true;
        else if (a=="--no-ortho") ortho=false;
        else if (a=="--ortho-maxk"&&i+1<argc) ortho_maxk=std::stoi(argv[++i]);
        else if (folder.empty()) folder=a;
    }
    if (stats_max_depth<1) stats_max_depth=1;
    if (ortho_maxk<1) ortho_maxk=1; if (ortho_maxk>3) ortho_maxk=3;

    std::vector<std::string> files;
    if (!single_file.empty()) files.push_back(single_file);
    else if (!folder.empty()) {
        try { for (const auto& e : fs::directory_iterator(folder))
                if (e.path().extension()==".cnf") files.push_back(e.path().string()); }
        catch (const std::exception& e) { std::cerr << "Ошибка: " << e.what() << "\n"; return 1; }
    } else {
        std::cerr << "Использование: " << argv[0] << " <папка> [опции]\n"
                     "  [--heur lin|sq] [--w2 K] [--d1-ratio R] [--p3 R] [--max-branch M]\n"
                     "  [--no-ortho] [--ortho-maxk 1..3]\n"
                     "  [--wide-buckets] [--keep-up2] [--pure-scan] [--no-relink-skip] [--legacy-relink]\n"
                     "  [--single F] [--log-every-node F] [--top-n K]\n"
                     "  [--csv F] [--depth-csv F] [--hist-csv F]\n"
                     "  [--no-cascade-stats] [--stats-verbose] [--stats-max-depth D]\n";
        return 1;
    }
    std::sort(files.begin(), files.end());
    if (files.empty()) { std::cerr << "Нет .cnf\n"; return 1; }

    std::ofstream node_log_stream;
    if (!node_log_path.empty()) {
        node_log_stream.open(node_log_path);
        if (!node_log_stream) { std::cerr << "Не могу открыть " << node_log_path << "\n"; return 1; }
    }
    std::ofstream csv;
    if (!csv_path.empty()) {
        csv.open(csv_path);
        if (!csv) { std::cerr << "Не могу открыть " << csv_path << "\n"; return 1; }
        csv << "file,N,M,V,gamma,sat,trunc,pick_2cnf,pick_3cnf,pick_fallback,up_conflict,empty_sat,"
               "dmax,avg_depth,time_sec,V_per_sec,bucket_cap,deg_max,"
               "ortho_triggers,ortho_clauses,ortho_units,ortho_dedup,ortho_taut,ortho_all_taut,"
               "dyn_max,dyn_node_conflicts,ortho_guard,score_clamp,dyn_anomaly,"
               "up_calls,up_mean,node_mean,bran_mean,inv_gamma,heur,w2,"
               "D_mean,D_sd,D_p50,A_mean,A_p50,A_max,A_frac,kraft_conf,kraft_all,"
               "up1c_mean,up1b_mean,conf_mean,local_d1,local_d2,assign_fail,pure_assigned\n";
    }

    Stats st;
    std::cout << std::fixed << std::setprecision(6);
    std::cout << "ЭВРИСТИКА: " << (heur_mode==0?(std::to_string(w2)+"*d2 + d3"):"d2^2 + d3") << "\n";
    std::cout << "ОРТОГОНАЛИЗАЦИЯ: " << (ortho?"ON":"OFF") << " maxk=" << ortho_maxk
              << "   2SAT solver: REMOVED\n";
    std::cout << "buckets=" << (wide?"wide":"tight") << " up2=" << (keep2?"kept":"removed")
              << " pure=" << (pscan?"scan":"bitset") << " relink_skip=" << rskip
              << " legacy=" << legacy << "\n";

    for (size_t i = 0; i < files.size(); ++i) {
        auto [nv, cls] = parse_dimacs(files[i]);
        if (!nv) continue;
        Formula f(nv, cls, w_score, heur_mode, w2, wide, keep2, pscan, rskip, legacy);
        if (cascade_stats) f.casc.init(nv, stats_max_depth);
        BranchCounter bc(d1_ratio, p3, max_branch, w_score);
        bc.ortho_enabled = ortho; bc.ortho_maxk = ortho_maxk;
        bc.init_var_hits(nv);
        if (node_log_stream) bc.node_log = &node_log_stream;
        std::string fn = fs::path(files[i]).filename().string();
        std::cerr << "[START] " << fn << " N=" << nv << " M=" << cls.size()
                  << " bucket_cap=" << f.bucket_cap << " deg_max=" << f.deg_max << "\n";

        auto t0 = std::chrono::high_resolution_clock::now();
        auto sat = bc.dpll(f);
        auto t1 = std::chrono::high_resolution_clock::now();
        std::chrono::duration<double> dt = t1 - t0;

        int sf; const char* ss;
        if (!sat.has_value()) { sf=-1; ss="TRUNC"; }
        else if (*sat) { sf=1; ss="True"; } else { sf=0; ss="False"; }
        double gamma = bc.n_branches>0 ? std::log2((double)bc.n_branches)/nv : 0.0;
        double avgd = bc.depth_count?(double)bc.depth_sum/bc.depth_count:0.0;
        double avgc = f.up_cascade_count?(double)f.up_cascade_sum/f.up_cascade_count:0.0;
        double vps = dt.count()>0?bc.n_branches/dt.count():0.0;

        std::vector<std::pair<long long,int>> hits;
        for (int v=1;v<=nv;++v) if (bc.var_hits[v]>0) hits.push_back({bc.var_hits[v],v});
        std::sort(hits.begin(),hits.end(),[](const auto&a,const auto&b){
            if (a.first!=b.first) return a.first>b.first; return a.second<b.second; });
        int show = std::min<int>(top_n,(int)hits.size());

        auto ua=f.casc.up.col_sums(), na=f.casc.node.col_sums(), ba=f.casc.bran.col_sums();
        DistSummary sU=summarize(ua.data(),(int)ua.size());
        DistSummary sN=summarize(na.data(),(int)na.size());
        DistSummary sB=summarize(ba.data(),(int)ba.size());
        DistSummary sD,sA,sU1c,sU1b,sC; double kc=0,ka=0;
        if (cascade_stats && !f.casc.n_kind_depth.empty()) {
            const auto& ld=f.casc.n_kind_depth[CascadeStats::K_CONFLICT];
            sD=summarize(ld.data(),(int)ld.size());
            auto va=f.casc.aconf.col_sums(); sA=summarize(va.data(),(int)va.size());
            auto v1c=f.casc.up1c.col_sums(); sU1c=summarize(v1c.data(),(int)v1c.size());
            auto v1b=f.casc.up1b.col_sums(); sU1b=summarize(v1b.data(),(int)v1b.size());
            auto vc=f.casc.conf.col_sums(); sC=summarize(vc.data(),(int)vc.size());
            kc=f.casc.kraft_conf; ka=f.casc.kraft_all;
        }
        double ig = gamma>0?1.0/gamma:0.0;
        st.add(bc.n_branches,nv,sf,bc.up_conflicts,bc.empty_sat,bc.dmax,bc.depth_count,dt.count(),bc,f);

        std::cout << "[" << i+1 << "/" << files.size() << "] " << fn
                  << ": N=" << nv << " M=" << cls.size() << " V=" << bc.n_branches
                  << " gamma=" << gamma << " sat=" << ss << " trunc=" << (sf==-1?1:0)
                  << " ortho=" << bc.ortho_triggers << "/" << bc.ortho_clauses
                  << " units=" << bc.ortho_units << " dynmax=" << f.dyn_max
                  << " p2=" << bc.pick_2cnf << " p3=" << bc.pick_3cnf
                  << " up_conflict=" << bc.up_conflicts << " empty_sat=" << bc.empty_sat
                  << " dmax=" << bc.dmax << " avg_depth=" << avgd << " top:";
        for (int k=0;k<show;++k) std::cout << " v" << hits[k].second << "(" << hits[k].first << ")";
        std::cout << " (" << dt.count() << " сек)\n";

        std::cerr << "[DIAG " << fn << "] up_iters=" << f.n_up_iters
                  << " up_cascade_avg=" << avgc << " up_cascade_max=" << f.up_cascade_max
                  << " dyn_max=" << f.dyn_max << " clamp=" << f.score_clamp
                  << " anom=" << f.dyn_occ_anomaly << " V/sec=" << (long long)vps << "\n";
        if (cascade_stats) {
            std::cerr << "[CASC " << fn << "]" << std::setprecision(3)
                      << " UP1c: mean=" << sU1c.mean << " p50=" << sU1c.p50
                      << " | D: mean=" << sD.mean << " sd=" << sD.sd
                      << " | A_leaf=" << sA.mean << " (" << (100.0*sA.mean/nv) << "% N)"
                      << " | kraft=" << ka << " | 1/gamma=" << ig
                      << std::setprecision(6) << "\n";
        }
        if (csv) {
            csv << fn << "," << nv << "," << cls.size() << "," << bc.n_branches << "," << gamma << ","
                << (sf==1?1:0) << "," << (sf==-1?1:0) << ","
                << bc.pick_2cnf << "," << bc.pick_3cnf << "," << bc.pick_fallback << ","
                << bc.up_conflicts << "," << bc.empty_sat << "," << bc.dmax << "," << avgd << ","
                << dt.count() << "," << vps << "," << f.bucket_cap << "," << f.deg_max << ","
                << bc.ortho_triggers << "," << bc.ortho_clauses << "," << bc.ortho_units << ","
                << bc.ortho_dedup << "," << bc.ortho_taut << "," << bc.ortho_all_taut << ","
                << f.dyn_max << "," << bc.dyn_node_conflicts << "," << bc.ortho_empty_guard << ","
                << f.score_clamp << "," << f.dyn_occ_anomaly << ","
                << sU.count << "," << sU.mean << "," << sN.mean << "," << sB.mean << "," << ig << ","
                << (heur_mode==0?"lin":"sq") << "," << w2 << ","
                << sD.mean << "," << sD.sd << "," << sD.p50 << ","
                << sA.mean << "," << sA.p50 << "," << sA.maxv << "," << (sA.mean/nv) << ","
                << kc << "," << ka << "," << sU1c.mean << "," << sU1b.mean << "," << sC.mean << ","
                << f.casc.local_d1 << "," << f.casc.local_d2 << "," << f.casc.assign_fail << ","
                << f.casc.pure_assigned << "\n";
        }
    }

    std::cout << "\n=== ИТОГ ===\n";
    std::cout << "Всего: n=" << st.n << ", среднее V=" << st.avg_V() << ", gamma=" << st.gamma() << "\n";
    std::cout << "SAT:   n=" << st.n_sat << ", среднее V=" << st.avg_V_sat() << ", gamma=" << st.gamma_sat() << "\n";
    std::cout << "UNSAT: n=" << st.n_unsat << ", среднее V=" << st.avg_V_unsat() << ", gamma=" << st.gamma_unsat() << "\n";
    std::cout << "TRUNC: n=" << st.n_trunc << "\n";
    std::cout << "up_conflict=" << st.up_conflicts << " empty_sat=" << st.empty_sat
              << " макс dmax=" << st.max_dmax << "\n";
    std::cout << "--- ортогонализация ---\n";
    std::cout << "triggers=" << st.o_trig << " clauses=" << st.o_cl << " units=" << st.o_un << "\n";
    std::cout << "dedup=" << st.o_dd << " taut=" << st.o_ta << " all_taut=" << st.o_at
              << " guard=" << st.o_guard << "\n";
    std::cout << "dyn_max=" << st.dyn_max << " dyn_node_conflicts=" << st.o_dynconf
              << " score_clamp=" << st.clamp << " dyn_occ_anomaly=" << st.dyn_anom << "\n";
    if (st.o_trig > 0) {
        std::cout << "клозов/триггер=" << (double)st.o_cl/st.o_trig
                  << " доля unit=" << (double)st.o_un/(st.o_cl?st.o_cl:1) << "\n";
    }
    std::cout << "--- производительность ---\n";
    std::cout << "Время всего: " << st.total_time << " сек\n";
    std::cout << "Ветвлений всего: " << st.sum_V
              << ", V/sec=" << (st.total_time>0?st.sum_V/st.total_time:0.0) << "\n";
    std::cout << "Узлов всего: " << st.total_nodes
              << ", узлов/sec=" << (st.total_time>0?st.total_nodes/st.total_time:0.0) << "\n";
    if (st.N_min != st.N_max)
        std::cout << "ВНИМАНИЕ: разные N (" << st.N_min << ".." << st.N_max << "), агрегаты смешаны!\n";
    if (st.clamp) std::cout << "ВНИМАНИЕ: score_clamp>0 — увеличьте DYN_SLACK или --wide-buckets\n";
    if (st.dyn_anom) std::cout << "ВНИМАНИЕ: dyn_occ_anomaly>0 — нарушен LIFO порядок dyn_occ\n";

    if (cascade_stats && st.n > 0) {
        auto pset = [&](const char* nm, const CascadeStats& cs, double g, long long ni) {
            if (!cs.enabled) return;
            std::cout << "\n================ КАСКАДЫ: " << nm << " ================\n";
            uint64_t tot=0; for (int k=0;k<CascadeStats::K_NKINDS;++k) tot+=cs.n_kind[k];
            std::cout << "Узлов всего: " << tot << "   (";
            for (int k=0;k<CascadeStats::K_NKINDS;++k) { if(k) std::cout<<", "; std::cout<<kind_name(k)<<"="<<cs.n_kind[k]; }
            std::cout << ")\n";
            print_model_block(std::cout, nm, cs, g, st.N, ni);
            uint64_t ot=0; for (auto x: cs.ortho_depth) ot+=x;
            if (ot) {
                std::cout << "\n--- ORTHO triggers по глубине (всего " << ot << ") ---\n";
                for (size_t d=0; d<cs.ortho_depth.size(); ++d)
                    if (cs.ortho_depth[d]) std::cout << "  d=" << d << ": " << cs.ortho_depth[d] << "\n";
            }
            print_dist_table(std::cout,"UP1 @ BRANCH",cs.up1b,cs.max_depth);
            print_dist_table(std::cout,"UP1 @ CONFLICT",cs.up1c,cs.max_depth);
            print_dist_table(std::cout,"BRAN (forced)",cs.bran,cs.max_depth);
            print_dist_table(std::cout,"CONF (forced)",cs.conf,cs.max_depth);
            if (stats_verbose) {
                print_dist_table(std::cout,"UP1 (все)",cs.up1,cs.max_depth);
                print_dist_table(std::cout,"NODE (forced)",cs.node,cs.max_depth);
                print_dist_table(std::cout,"A_leaf",cs.aconf,cs.max_depth);
            }
        };
        bool dup = (st.n_sat==0 && st.n_trunc==0);
        if (!dup) pset("ALL", st.agg_all, st.gamma(), st.n);
        if (st.n_unsat>0) pset(dup?"UNSAT (=ALL)":"UNSAT", st.agg_unsat, st.gamma_unsat(), st.n_unsat);
        if (stats_verbose && st.n_sat>0) pset("SAT", st.agg_sat, st.gamma_sat(), st.n_sat);

        auto dump = [&](std::ostream& os, bool full) {
            auto one=[&](const char* nm, const CascadeStats& cs){
                if (!cs.enabled) return;
                if (full) {
                    dump_hist_csv(os,nm,"up1",cs.up1,cs.max_depth);
                    dump_hist_csv(os,nm,"up1c",cs.up1c,cs.max_depth);
                    dump_hist_csv(os,nm,"up1b",cs.up1b,cs.max_depth);
                    dump_hist_csv(os,nm,"node",cs.node,cs.max_depth);
                    dump_hist_csv(os,nm,"bran",cs.bran,cs.max_depth);
                    dump_hist_csv(os,nm,"conf",cs.conf,cs.max_depth);
                    dump_hist_csv(os,nm,"aleaf",cs.aconf,cs.max_depth);
                } else {
                    dump_depth_csv(os,nm,"up1",cs.up1,cs.max_depth);
                    dump_depth_csv(os,nm,"up1c",cs.up1c,cs.max_depth);
                    dump_depth_csv(os,nm,"up1b",cs.up1b,cs.max_depth);
                    dump_depth_csv(os,nm,"node",cs.node,cs.max_depth);
                    dump_depth_csv(os,nm,"bran",cs.bran,cs.max_depth);
                    dump_depth_csv(os,nm,"conf",cs.conf,cs.max_depth);
                    dump_depth_csv(os,nm,"aleaf",cs.aconf,cs.max_depth);
                }
            };
            one("all",st.agg_all); one("sat",st.agg_sat); one("unsat",st.agg_unsat);
        };
        if (!depth_csv_path.empty()) {
            std::ofstream df(depth_csv_path);
            if (df) { df << "set,type,depth,count,mean,sd,mode,p10,p25,p50,p75,p90,p95,p99,p999,max\n";
                      df << std::setprecision(6); dump(df,false);
                      std::cerr << "[OK] depth-csv -> " << depth_csv_path << "\n"; }
        }
        if (!hist_csv_path.empty()) {
            std::ofstream hf(hist_csv_path);
            if (hf) { hf << "set,type,depth,len,count\n"; dump(hf,true);
                      std::cerr << "[OK] hist-csv -> " << hist_csv_path << "\n"; }
        }
    }
    return 0;
}