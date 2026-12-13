#!/usr/bin/env python3
"""Fast resumable finisher for remaining uncached ports in universal_142_duals.json."""
import json, os, sys, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import flint

sys.path.insert(0, "/srv/work/pc-main/scout-c74/universal-matroid-ss")
from extract_headline_certs import build_lp, lcm_list, OUT_DIR
from extract_universal_142 import enumerate_39_and_142, find_v5_embeddings

PORT_CACHE = os.path.join(OUT_DIR, "ports_cache")
os.makedirs(PORT_CACHE, exist_ok=True)

def exact_dual_fast(lp, target_num, target_den, w_init, label=""):
    t0 = time.time()
    n_cols = lp["n_cols"]; R_col = lp["R_col"]; o0 = lp["base_orb"][1]
    eq_act_idx = list(range(1, len(lp["eq_rows"])))
    ne = len(eq_act_idx)

    res_d = None; ub_act_idx = None
    for thresh in (1e-8, 1e-10, 1e-12, 1e-14):
        ub_act_idx = [i for i in range(len(lp["ub_rows"])) if w_init[i] > thresh]
        for i in range(len(lp["ub_rows"])):
            if lp["ub_meta"][i]["kind"] == "share_bound" and i not in ub_act_idx:
                ub_act_idx.append(i)
        ub_act_idx = sorted(set(ub_act_idx))
        nu = len(ub_act_idx)
        n_dvars = nu + 2*ne + n_cols
        rows_d, cols_d, data_d = [], [], []
        for k, ri in enumerate(ub_act_idx):
            for col, val in lp["ub_rows"][ri]:
                rows_d.append(col); cols_d.append(k); data_d.append(float(val))
        for k, rj in enumerate(eq_act_idx):
            for col, val in lp["eq_rows"][rj]:
                rows_d.append(col); cols_d.append(nu+k); data_d.append(-float(val))
                rows_d.append(col); cols_d.append(nu+ne+k); data_d.append(float(val))
        for col in range(n_cols):
            rows_d.append(col); cols_d.append(nu+2*ne+col); data_d.append(-1.0)
        A_d = coo_matrix((data_d, (rows_d, cols_d)), shape=(n_cols, n_dvars)).tocsr()
        b_d = np.zeros(n_cols); b_d[R_col] = -1.0; b_d[o0] = target_num / target_den
        c_d = np.zeros(n_dvars); c_d[:nu] = 1.0; c_d[nu:nu+2*ne] = 0.05; c_d[nu+2*ne:] = 0.01
        res_d = linprog(c_d, A_eq=A_d, b_eq=b_d, bounds=[(0.0, None)]*n_dvars,
                        method="highs-ds", options={"time_limit": 25.0})
        if res_d.status == 0:
            break
    if res_d is None or res_d.status != 0:
        return None

    nu = len(ub_act_idx)
    xd = res_d.x
    w_sp = xd[:nu]; u_sp = xd[nu:nu+ne] - xd[nu+ne:nu+2*ne]; s_sp = xd[nu+2*ne:]
    nz_w = [k for k in range(nu) if w_sp[k] > 1e-10]
    nz_u = [k for k in range(ne) if abs(u_sp[k]) > 1e-10]
    nz_s = [k for k in range(n_cols) if s_sp[k] > 1e-10]

    def check_rat(W_f, U_f, S_f):
        res_col = [Fraction(0)]*n_cols
        res_col[R_col] += 1; res_col[o0] -= Fraction(target_num, target_den)
        for ri, fv in W_f.items():
            for col, val in lp["ub_rows"][ri]: res_col[col] += fv * val
        for rj, fv in U_f.items():
            for col, val in lp["eq_rows"][rj]: res_col[col] -= fv * val
        for col, fv in S_f.items(): res_col[col] -= fv
        return [c for c in range(n_cols) if res_col[c] != 0]

    W_f = {ub_act_idx[k]: Fraction(float(w_sp[k])).limit_denominator(1000000) for k in nz_w}
    U_f = {eq_act_idx[k]: Fraction(float(u_sp[k])).limit_denominator(1000000) for k in nz_u}
    S_f = {k: Fraction(float(s_sp[k])).limit_denominator(1000000) for k in nz_s}
    if check_rat(W_f, U_f, S_f):
        active_rows = set(); col_entries = []
        for k in nz_w:
            ent = lp["ub_rows"][ub_act_idx[k]]; col_entries.append(ent)
            for r, _ in ent: active_rows.add(r)
        for k in nz_u:
            ent = [(r, -v) for r, v in lp["eq_rows"][eq_act_idx[k]]]; col_entries.append(ent)
            for r, _ in ent: active_rows.add(r)
        for col in nz_s:
            col_entries.append([(col, -1)]); active_rows.add(col)
        active_rows.add(R_col); active_rows.add(o0)
        row_list = sorted(active_rows); row_pos = {r: i for i, r in enumerate(row_list)}
        nr = len(row_list); nv = len(col_entries)
        aug = flint.fmpq_mat(nr, nv + 1)
        for j, ent in enumerate(col_entries):
            for r, v in ent: aug[row_pos[r], j] = v
        aug[row_pos[R_col], nv] = flint.fmpq(-1)
        aug[row_pos[o0], nv] = flint.fmpq(target_num, target_den)
        rref_m, rank = aug.rref()
        y_sol = [Fraction(0)]*nv
        for r in range(rank):
            p = -1
            for j in range(nv + 1):
                if rref_m[r, j] != 0: p = j; break
            if p >= nv: return None
            qval = rref_m[r, nv]
            y_sol[p] = Fraction(int(qval.p), int(qval.q))
        W_f = {}; U_f = {}; S_f = {}; idx = 0
        for k in nz_w:
            if y_sol[idx] != 0: W_f[ub_act_idx[k]] = y_sol[idx]
            idx += 1
        for k in nz_u:
            if y_sol[idx] != 0: U_f[eq_act_idx[k]] = y_sol[idx]
            idx += 1
        for col in nz_s:
            if y_sol[idx] != 0: S_f[col] = y_sol[idx]
            idx += 1
        if check_rat(W_f, U_f, S_f): return None

    if any(v <= 0 for v in W_f.values()) or any(v <= 0 for v in S_f.values()):
        return None
    all_dens = [target_den] + [v.denominator for v in W_f.values()] + [v.denominator for v in U_f.values()] + [v.denominator for v in S_f.values()]
    scale = lcm_list(all_dens)
    rhs_int = (scale * target_num) // target_den
    W_int = [[ri, int(fv * scale), lp["ub_meta"][ri]] for ri, fv in sorted(W_f.items())]
    U_int = [[rj, int(fv * scale), lp["eq_meta"][rj]] for rj, fv in sorted(U_f.items())]
    S_int = [[col, int(fv * scale)] for col, fv in sorted(S_f.items())]
    acc = [0]*n_cols
    acc[R_col] += scale; acc[o0] -= rhs_int
    for ri, wv, _ in W_int:
        for col, val in lp["ub_rows"][ri]: acc[col] += wv * val
    for rj, uv, _ in U_int:
        for col, val in lp["eq_rows"][rj]: acc[col] -= uv * val
    for col, sv in S_int: acc[col] -= sv
    if not all(v == 0 for v in acc): return None
    print(f"  [DUAL {lp['name']} {label}] ({time.time()-t0:.1f}s) EXACT {target_num}/{target_den} | |W|={len(W_int)} |U|={len(U_int)} |S|={len(S_int)}", flush=True)
    return {
        "label": label, "target_num": target_num, "target_den": target_den,
        "scale": scale, "rhs_int": rhs_int, "W": W_int, "U": U_int, "S": S_int,
        "n_cols": n_cols, "n_ub": len(lp["ub_rows"]), "n_eq": len(lp["eq_rows"])
    }

def extract_one(port):
    pid = port["port_id"]; mid = port["matroid_id"]; mq_strs = port["mq_strs"]
    cpath = os.path.join(PORT_CACHE, f"port_{pid:03d}.json")
    if os.path.exists(cpath):
        with open(cpath) as fh: return json.load(fh)
    ch_rel_set = set(port["ch_rel"])
    p12 = list(range(12)); p12[8],p12[9],p12[10],p12[11] = 10,11,8,9
    embs = find_v5_embeddings(ch_rel_set)
    embs_sorted = sorted(embs, key=lambda e: 0 if (0 in e[0] or 0 in e[1]) else 1)

    def quick_val(specs):
        lp = build_lp(f"M{mid}P{pid}", mq_strs, specs)
        c = np.zeros(lp["n_cols"]); c[lp["R_col"]] = 1.0
        res = linprog(c, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                      A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                      bounds=[(0.0, None)]*lp["n_cols"], method="highs-ipm",
                      options={"ipm_optimality_tolerance": 1e-11})
        if res.status != 0: return -1.0, lp, None
        return res.fun, lp, -res.ineqlin.marginals

    chosen_specs = None; chosen_val = 0.0; best_lp = None; best_w = None; chosen_tag = ""
    for eidx, (P0, P3, P1, P2) in enumerate(embs_sorted):
        m0 = (1<<P0[0])|(1<<P0[1]); m3 = (1<<P3[0])|(1<<P3[1])
        z12 = sorted(P1 + P2)
        specs = [([([m0, m3], z12), ([m0, m3], z12)], [p12])]
        v, lp, w = quick_val(specs)
        if v > chosen_val + 1e-7:
            chosen_val = v; chosen_specs = specs; best_lp = lp; best_w = w; chosen_tag = f"2c_emb{eidx}"
        if chosen_val >= 53/47 - 1e-6: break

    if chosen_val < 53/47 - 1e-6:
        for eidx, (P0, P3, P1, P2) in enumerate(embs_sorted):
            z12 = sorted(P1 + P2)
            s_1c = ([([1<<v for v in P0+P3], z12)], None)
            pairs = [P0, P1, P2, P3]
            d_pair = [P for P in pairs if 0 in P][0]
            other_d = [v for v in d_pair if v != 0][0]
            rem_pairs = [P for P in pairs if P != d_pair]
            for ic in range(3):
                cp = rem_pairs[ic]
                o1, o2 = [rem_pairs[j] for j in range(3) if j != ic]
                for a, b in [(o1[0], o2[0]), (o1[0], o2[1]), (o1[1], o2[0]), (o1[1], o2[1])]:
                    s_zy = ([([1<<cp[0], 1<<cp[1]], sorted([other_d, a, b]))], None)
                    specs = [s_1c, s_zy]
                    v, lp, w = quick_val(specs)
                    if v > chosen_val + 1e-7:
                        chosen_val = v; chosen_specs = specs; best_lp = lp; best_w = w; chosen_tag = f"prunedZY_emb{eidx}"
                    if chosen_val >= 53/47 - 1e-6: break
                if chosen_val >= 53/47 - 1e-6: break
            if chosen_val >= 53/47 - 1e-6: break

    assert chosen_val >= 53/47 - 1e-6, f"Port {pid} failed: {chosen_val}"
    cand_fracs = []
    for lim in (500, 1000, 10000):
        f = Fraction(chosen_val).limit_denominator(lim)
        if f >= Fraction(53, 47) and float(f) <= chosen_val + 1e-8 and f not in cand_fracs:
            cand_fracs.append(f)
    for fallback in (Fraction(8,7), Fraction(561,491), Fraction(53,47)):
        if float(fallback) <= chosen_val + 1e-8 and fallback not in cand_fracs:
            cand_fracs.append(fallback)
    dual = None; final_f = None
    for f in cand_fracs:
        d = exact_dual_fast(best_lp, f.numerator, f.denominator, best_w, f"P{pid}_{chosen_tag}")
        if d is not None:
            dual = d; final_f = f; break
    assert dual is not None, f"Port {pid} exact_dual_fast failed for {cand_fracs} (chosen_val={chosen_val})!"
    blocks_json = [{"steps": [[list(sb), list(cv)] for sb, cv in st], "extra_perms": ep} for st, ep in chosen_specs]
    out = {
        "port_id": pid, "matroid_id": mid, "local_port_idx": port["local_port_idx"],
        "dealer": port["dealer"], "n_ch": port["n_ch"], "mq_strs": mq_strs,
        "aut_order": len(best_lp["g8"]), "tag": chosen_tag,
        "bound": [final_f.numerator, final_f.denominator],
        "blocks": blocks_json, "dual": dual
    }
    with open(cpath, "w") as fh: json.dump(out, fh, separators=(",", ":"))
    return out

if __name__ == "__main__":
    t0 = time.time()
    _, _, ports = enumerate_39_and_142()
    missing = [p for p in ports if not os.path.exists(os.path.join(PORT_CACHE, f"port_{p['port_id']:03d}.json"))]
    print(f"Finishing {len(missing)} remaining uncached ports (already have {142-len(missing)}/142)...", flush=True)
    with ProcessPoolExecutor(max_workers=12) as ex:
        list(ex.map(extract_one, missing))
    all_certs = [json.load(open(os.path.join(PORT_CACHE, f"port_{i:03d}.json"))) for i in range(142)]
    out_path = os.path.join(OUT_DIR, "universal_142_duals.json")
    with open(out_path, "w") as fh: json.dump(all_certs, fh, separators=(",", ":"))
    bounds_cnt = Counter(f"{c['bound'][0]}/{c['bound'][1]}" for c in all_certs)
    tags_cnt = Counter("prunedZY" if "prunedZY" in c["tag"] else "2c" for c in all_certs)
    min_b = min(Fraction(c["bound"][0], c["bound"][1]) for c in all_certs)
    max_s = max(len(c["dual"]["S"]) for c in all_certs)
    tot_w = sum(len(c["dual"]["W"]) for c in all_certs)
    tot_u = sum(len(c["dual"]["U"]) for c in all_certs)
    print(f"\n=== ALL 142/142 UNIVERSAL CERTIFICATES COMPLETE IN {time.time()-t0:.1f}s ===", flush=True)
    print(f"  File: {out_path} ({os.path.getsize(out_path)//1024} KB)", flush=True)
    print(f"  Global min bound: {min_b} = {float(min_b):.10f} | Max |S|: {max_s} | Total |W|: {tot_w} | Total |U|: {tot_u}", flush=True)
    print(f"  Method split: {dict(tags_cnt)}", flush=True)
    print(f"  Bound distribution: {dict(bounds_cnt)}", flush=True)