// main.cpp — CLI + DIMACS + CSV-экспорт + верификация модели.

#include "formula.hpp"
#include "solver.hpp"
#include "stats.hpp"

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <vector>

namespace fs = std::filesystem;

std::pair<int, std::vector<std::vector<int>>> parse_dimacs(const std::string& path) {
    std::ifstream f(path);
    int nv = 0;
    std::vector<std::vector<int>> cs;
    std::string line;
    while (std::getline(f, line)) {
        if (line.empty() || line[0] == 'c' || line[0] == '%') continue;
        if (line[0] == 'p') {
            std::stringstream ss(line);
            std::string a, b;
            int m = 0;
            ss >> a >> b >> nv >> m;
            continue;
        }
        std::stringstream ss(line);
        int lit;
        std::vector<int> ls;
        while (ss >> lit && lit != 0) ls.push_back(lit);
        if (!ls.empty()) cs.push_back(ls);
    }
    return {nv, cs};
}

int main(int argc, char* argv[]) {
    std::string folder, single_file, csv_path, node_log_path;
    int la_topk = 0, heur = 0, top_n = 5;
    bool ortho = false;                       // по умолчанию OFF
    double d1_ratio = 1.0;
    long long w_mult = -1;                    // -1 → авто (129 / 160)
    long long max_branch = 1000000000LL;
    int stats_max_depth = 128;
    bool cascade_stats = true, stats_verbose = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if      (a == "--lookahead" && i+1 < argc) la_topk = std::stoi(argv[++i]);
        else if (a == "--ortho")                    ortho = true;
        else if (a == "--no-ortho")                 ortho = false;
        else if (a == "--d1-ratio" && i+1 < argc)   d1_ratio = std::stod(argv[++i]);
        else if (a == "--w" && i+1 < argc)          w_mult = std::stoll(argv[++i]);
        else if (a == "--heur" && i+1 < argc)       { std::string h = argv[++i]; heur = (h=="sq"||h=="d2sq") ? 1 : 0; }
        else if (a == "--max-branch" && i+1 < argc) max_branch = std::stoll(argv[++i]);
        else if (a == "--single" && i+1 < argc)     single_file = argv[++i];
        else if (a == "--csv" && i+1 < argc)        csv_path = argv[++i];
        else if (a == "--log-every-node" && i+1 < argc) node_log_path = argv[++i];
        else if (a == "--top-n" && i+1 < argc)      top_n = std::stoi(argv[++i]);
        else if (a == "--no-cascade-stats")         cascade_stats = false;
        else if (a == "--stats-verbose")            stats_verbose = true;
        else if (a == "--stats-max-depth" && i+1 < argc) stats_max_depth = std::stoi(argv[++i]);
        else if (folder.empty())                    folder = a;
    }
    if (top_n < 0) top_n = 0;
    if (stats_max_depth < 1) stats_max_depth = 1;

    if (w_mult < 0) w_mult = (la_topk > 0) ? 160 : 129;

    std::vector<std::string> files;
    if (!single_file.empty()) files.push_back(single_file);
    else if (!folder.empty()) {
        try {
            for (const auto& e : fs::directory_iterator(folder))
                if (e.path().extension() == ".cnf") files.push_back(e.path().string());
        } catch (const std::exception& e) {
            std::cerr << "Ошибка обхода папки: " << e.what() << "\n";
            return 1;
        }
    } else {
        std::cerr << "Usage: " << argv[0]
                  << " <folder|--single F> [--lookahead K] [--ortho] [--heur lin|sq]"
                     " [--w M] [--d1-ratio R] [--max-branch M] [--top-n K]"
                     " [--csv F] [--log-every-node F]"
                     " [--no-cascade-stats] [--stats-verbose] [--stats-max-depth D]\n";
        return 1;
    }
    std::sort(files.begin(), files.end());
    if (files.empty()) { std::cerr << "Нет .cnf файлов\n"; return 1; }

    std::ofstream node_log_stream;
    if (!node_log_path.empty()) {
        node_log_stream.open(node_log_path);
        if (!node_log_stream) { std::cerr << "Не могу открыть " << node_log_path << "\n"; return 1; }
    }

    std::ofstream csv;
    if (!csv_path.empty()) {
        csv.open(csv_path);
        if (!csv) { std::cerr << "Не могу открыть " << csv_path << "\n"; return 1; }
        csv << "file,N,M,V,gamma,mean_log2_V,se_log2_V,p50_V,sat,trunc,"
               "pick_2cnf,pick_3cnf,pick_fallback,up_conflict,empty_sat,"
               "dmax,avg_depth,time_sec,V_per_sec,bucket_cap,deg_max,"
               "la_calls,la_failed_lit,la_common,la_unsat,"
               "ortho_triggers,ortho_clauses,ortho_units,ortho_dedup,ortho_taut,ortho_all_taut,"
               "dyn_max,dyn_node_conflicts,ortho_guard,score_clamp,dyn_anomaly,"
               "w_mult,heur,lookahead,ortho_flag\n";
    }

    Stats st;
    std::cout << std::fixed << std::setprecision(6);
    std::cout << "LOOKAHEAD=" << la_topk
              << "  ORTHO=" << (ortho ? "ON" : "OFF")
              << "  HEUR=" << (heur == 0 ? "linear" : "square")
              << "  w_mult=" << w_mult << "\n";

    for (size_t i = 0; i < files.size(); ++i) {
        auto [nv, cls] = parse_dimacs(files[i]);
        if (!nv) continue;

        Formula f(nv, cls, heur, w_mult);
        f.ortho_maxk = 3;
        if (cascade_stats) f.casc.init(nv, stats_max_depth);

        BranchCounter bc(d1_ratio, max_branch, w_mult);
        bc.la_topk = la_topk;
        bc.ortho_enabled = ortho;
        bc.init_var_hits(nv);
        if (node_log_stream) bc.node_log = &node_log_stream;

        std::string fn = fs::path(files[i]).filename().string();
        std::cerr << "[START] " << fn << " N=" << nv << " M=" << cls.size()
                  << " bucket_cap=" << f.bucket_cap << " deg_max=" << f.deg_max << "\n";

        auto t0 = std::chrono::high_resolution_clock::now();
        auto sat = bc.dpll(f);
        auto t1 = std::chrono::high_resolution_clock::now();
        std::chrono::duration<double> dt = t1 - t0;

        // ---- Статус ----
        int sf;
        const char* ss;
        if (!sat.has_value()) { sf = -1; ss = "TRUNC"; }
        else if (*sat)        { sf =  1; ss = "SAT";   }
        else                  { sf =  0; ss = "UNSAT"; }

        if (sf == 1) {
            // SAT: назначения сохранены НАМЕРЕННО (модель). Проверяем верификатором.
            if (!f.verify_model(cls)) {
                std::cerr << "[FATAL] verify_model failed on " << fn << "\n";
                return 2;
            }
        } else {
            // UNSAT/TRUNC: состояние должно быть чистым.
            bool dirty = (f.n_assigned != 0)
                      || (f.history.size() != 0)
                      || (f.n_active_clauses != (int)cls.size());
            int orig_units = 0;
            for (const auto& c : cls) if (c.size() == 1) orig_units++;
            int active_units = 0;
            for (int cid = 0; cid < f.n_static_clauses; ++cid)
                if (f.is_active(cid) && f.clauses[cid].current_size == 1) active_units++;
            if (active_units != orig_units) dirty = true;

            if (dirty) {
                std::cerr << "[FATAL] dirty state after non-SAT dpll: assigned="
                          << f.n_assigned
                          << " history=" << f.history.size()
                          << " active=" << f.n_active_clauses
                          << " (expected " << cls.size() << ")"
                          << " units=" << f.unit_count << "\n";
                return 3;
            }
        }

        double gamma = bc.n_branches > 0 ? std::log2((double)bc.n_branches) / nv : 0.0;
        double avgd  = bc.depth_count ? (double)bc.depth_sum / bc.depth_count : 0.0;
        double vps   = dt.count() > 0 ? bc.n_branches / dt.count() : 0.0;

        // ---- Top-N переменных по частоте выбора ----
        std::vector<std::pair<long long,int>> hits;
        hits.reserve(nv);
        for (int v = 1; v <= nv; ++v)
            if (bc.var_hits[v] > 0) hits.push_back({bc.var_hits[v], v});
        std::sort(hits.begin(), hits.end(), [](const auto& a, const auto& b) {
            if (a.first != b.first) return a.first > b.first;
            return a.second < b.second;
        });
        int show = std::min<int>(top_n, (int)hits.size());

        std::vector<long long> ortho_stats = {
            bc.ortho_triggers, bc.ortho_clauses, bc.ortho_units,
            bc.ortho_dedup, bc.ortho_taut, bc.ortho_all_taut,
            bc.dyn_node_conflicts, bc.ortho_empty_guard
        };
        st.add(bc.n_branches, nv, sf, bc.up_conflicts, bc.empty_sat,
               bc.dmax, bc.depth_count, dt.count(), &f.casc, ortho_stats,
               f.dyn_max, f.dyn_occ_anomaly, f.score_clamp);

        std::cout << "[" << i+1 << "/" << files.size() << "] " << fn
                  << ": N=" << nv << " M=" << cls.size() << " V=" << bc.n_branches
                  << " gamma=" << gamma << " sat=" << ss
                  << " la=" << bc.la_calls << "/" << bc.la_failed_lit
                  << " ortho=" << bc.ortho_triggers << "/" << bc.ortho_clauses
                  << " dynmax=" << f.dyn_max
                  << " dmax=" << bc.dmax << " avg_depth=" << avgd << " top:";
        for (int k = 0; k < show; ++k)
            std::cout << " v" << hits[k].second << "(" << hits[k].first << ")";
        std::cout << " (" << dt.count() << " sec)\n";

        std::cerr << "[DIAG " << fn << "] dyn_max=" << f.dyn_max
                  << " clamp=" << f.score_clamp
                  << " anom=" << f.dyn_occ_anomaly
                  << " V/sec=" << (long long)vps << "\n";

        if (csv) {
            csv << fn << "," << nv << "," << cls.size() << "," << bc.n_branches << ","
                << gamma << ","
                << (bc.n_branches > 0 ? std::log2((double)bc.n_branches) : 0.0) << ","
                << "0,0,"
                << (sf == 1 ? 1 : 0) << "," << (sf == -1 ? 1 : 0) << ","
                << bc.pick_2cnf << "," << bc.pick_3cnf << "," << bc.pick_fallback << ","
                << bc.up_conflicts << "," << bc.empty_sat << ","
                << bc.dmax << "," << avgd << "," << dt.count() << "," << vps << ","
                << f.bucket_cap << "," << f.deg_max << ","
                << bc.la_calls << "," << bc.la_failed_lit << ","
                << bc.la_common << "," << bc.la_unsat << ","
                << bc.ortho_triggers << "," << bc.ortho_clauses << "," << bc.ortho_units << ","
                << bc.ortho_dedup << "," << bc.ortho_taut << "," << bc.ortho_all_taut << ","
                << f.dyn_max << "," << bc.dyn_node_conflicts << "," << bc.ortho_empty_guard << ","
                << f.score_clamp << "," << f.dyn_occ_anomaly << ","
                << w_mult << "," << (heur == 0 ? "lin" : "sq") << ","
                << la_topk << "," << (ortho ? 1 : 0) << "\n";
        }
    }

    std::cout << "\n=== ИТОГ ===\n";
    std::cout << "КОНФИГ: LOOKAHEAD=" << la_topk
              << "  ORTHO=" << (ortho ? "ON" : "OFF")
              << "  HEUR=" << (heur == 0 ? "linear" : "square")
              << "  w_mult=" << w_mult
              << "  d1_ratio=" << d1_ratio
              << "  max_branch=" << max_branch
              << "  cascade_stats=" << (cascade_stats ? "on" : "off")
              << "  stats_max_depth=" << stats_max_depth
              << "  files=" << files.size() << "\n";
    std::cout << "n=" << st.n
              << "  среднее V=" << st.avg_V()
              << "  E[log2 V]=" << st.mean_log2_V()
              << " ± " << st.se_log2_V()
              << "  p50(V)=" << st.p50_V() << "\n";
    std::cout << "gamma (арифм.)  = " << st.gamma() << "\n";
    std::cout << "gamma (геом.)   = " << st.gamma_geom() << "\n";
    std::cout << "SAT:   n=" << st.n_sat   << "  gamma=" << st.gamma_sat()   << "\n";
    std::cout << "UNSAT: n=" << st.n_unsat << "  gamma=" << st.gamma_unsat() << "\n";
    std::cout << "TRUNC: n=" << st.n_trunc << "  dmax=" << st.max_dmax << "\n";
    std::cout << "up_conflict=" << st.up_conflicts
              << "  empty_sat=" << st.empty_sat << "\n";
    std::cout << "--- ортогонализация ---\n";
    std::cout << "triggers=" << st.o_trig << " clauses=" << st.o_cl
              << " units=" << st.o_un << "\n";
    std::cout << "dedup=" << st.o_dd << " taut=" << st.o_ta
              << " all_taut=" << st.o_at << " guard=" << st.o_guard << "\n";
    std::cout << "dyn_max=" << st.dyn_max
              << " dyn_node_conflicts=" << st.o_dynconf
              << " score_clamp=" << st.clamp
              << " dyn_occ_anomaly=" << st.dyn_anom << "\n";
    if (st.o_trig > 0) {
        std::cout << "клозов/триггер=" << (double)st.o_cl / st.o_trig
                  << "  доля unit=" << (double)st.o_un / (st.o_cl ? st.o_cl : 1) << "\n";
    }
    std::cout << "--- производительность ---\n";
    std::cout << "Время всего: " << st.total_time << " сек\n";
    std::cout << "Ветвлений всего: " << st.sum_V
              << ", V/sec=" << (st.total_time > 0 ? st.sum_V / st.total_time : 0.0) << "\n";
    std::cout << "Узлов всего: " << st.total_nodes
              << ", узлов/sec=" << (st.total_time > 0 ? st.total_nodes / st.total_time : 0.0) << "\n";

    if (st.N_min != st.N_max)
        std::cout << "ВНИМАНИЕ: разные N (" << st.N_min << ".." << st.N_max
                  << "), агрегаты смешаны!\n";
    if (st.clamp)
        std::cout << "ВНИМАНИЕ: score_clamp>0 — увеличьте DYN_SLACK или --wide-buckets\n";
    if (st.dyn_anom)
        std::cout << "ВНИМАНИЕ: dyn_occ_anomaly>0 — нарушен LIFO-порядок dyn_occ\n";

    if (stats_verbose) {
        std::cout << "\n--- verbose ---\n";
        std::cout << "файлов=" << files.size()
                  << "  cascade_stats=" << (cascade_stats ? "on" : "off")
                  << "  stats_max_depth=" << stats_max_depth
                  << "  w_mult=" << w_mult
                  << "  heur=" << (heur == 0 ? "lin" : "sq") << "\n";
    }

    return 0;
}