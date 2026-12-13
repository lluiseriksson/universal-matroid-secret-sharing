#!/usr/bin/env python3
"""
Complete combinatorial classification (743 -> 39 matroids -> 142 ports) AND
exact zero-slack integer Farkas dual certificate extraction for ALL 142/142 ports
across all 39 non-Ingleton 8-point sparse paving matroids (pure Copy Lemma, zero exchangeability,
standard G_8 orbits, FLINT exact rational linear algebra).
"""
import itertools, json, math, os, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
import sys
sys.path.insert(0, "/srv/work/pc-main/scout-c74/universal-matroid-ss")
from extract_headline_certs import apply_perm, build_lp, exact_dual, OUT_DIR

def enumerate_39_and_142():
    V5 = [frozenset(s) for s in [(0,1,2,3),(0,1,4,5),(2,3,4,5),(2,3,6,7),(4,5,6,7)]]
    FORB = frozenset((0,1,6,7))
    all4 = [frozenset(s) for s in itertools.combinations(range(8), 4)]
    cands = [X for X in all4 if X not in V5 and X != FORB and all(len(X & H) <= 2 for H in V5)]
    n_c = len(cands)
    compat = [0]*n_c
    for i in range(n_c):
        for j in range(n_c):
            if i != j and len(cands[i] & cands[j]) <= 2: compat[i] |= (1 << j)
    cliques = []
    def dfs(idx, cm, am):
        cliques.append(cm); m = am
        while m:
            lb = m & -m; j = lb.bit_length()-1; m ^= lb
            if j >= idx: dfs(j+1, cm|(1<<j), am & compat[j])
    dfs(0, 0, (1<<n_c)-1)

    def to_masks(cm):
        ms = [sum(1<<v for v in s) for s in V5]
        x = cm
        while x: lb = x & -x; j = lb.bit_length()-1; x ^= lb; ms.append(sum(1<<v for v in cands[j]))
        return frozenset(ms)

    def inv(ms):
        vdeg = tuple(sorted(sum(1 for m in ms if (m>>v)&1) for v in range(8)))
        pdeg = tuple(sorted(sum(1 for m in ms if (m>>u)&1 and (m>>v)&1) for u in range(8) for v in range(u+1,8)))
        inter = tuple(sorted(sum(1 for m2 in ms if bin(m1 & m2).count("1") == 2) for m1 in ms))
        return (len(ms), vdeg, pdeg, inter)

    def find_iso(ms1, ms2):
        d1 = [sum(1 for m in ms1 if (m>>v)&1) for v in range(8)]
        d2 = [sum(1 for m in ms2 if (m>>v)&1) for v in range(8)]
        by_d2 = {}
        for v, d in enumerate(d2): by_d2.setdefault(d, []).append(v)
        order = sorted(range(8), key=lambda v: len(by_d2[d1[v]]))
        p = [-1]*8; used = [False]*8
        def bt(k):
            if k == 8:
                for m in ms1:
                    if apply_perm(m, p) not in ms2: return False
                return True
            v = order[k]
            for w in by_d2[d1[v]]:
                if not used[w]:
                    p[v] = w; used[w] = True
                    if bt(k+1): return True
                    used[w] = False
            return False
        if bt(0): return list(p)
        return None

    buckets = {}; uniq_matroids = []; labeled_maps = []
    for cm in cliques:
        ms = to_masks(cm); iv = inv(ms); b = buckets.setdefault(iv, [])
        found = None
        for mid, prev in b:
            perm = find_iso(ms, prev)
            if perm is not None:
                found = (mid, perm); break
        if found is None:
            mid = len(uniq_matroids)
            uniq_matroids.append(ms)
            b.append((mid, ms))
            labeled_maps.append({"ch_masks": sorted(ms), "class_id": mid, "perm_to_canon": list(range(8))})
        else:
            labeled_maps.append({"ch_masks": sorted(ms), "class_id": found[0], "perm_to_canon": found[1]})

    assert len(cliques) == 743 and len(uniq_matroids) == 39

    # Compute full Aut(M) and canonical port orbits for each of the 39 matroids!
    matroid_records = []
    ports = []
    for mid, ms in enumerate(uniq_matroids):
        d1 = [sum(1 for m in ms if (m>>v)&1) for v in range(8)]
        by_d = {}
        for v, d in enumerate(d1): by_d.setdefault(d, []).append(v)
        order = sorted(range(8), key=lambda v: len(by_d[d1[v]]))
        auts = []; p = [-1]*8; used = [False]*8
        def bt_aut(k):
            if k == 8:
                for m in ms:
                    if apply_perm(m, p) not in ms: return
                auts.append(list(p)); return
            v = order[k]
            for w in by_d[d1[v]]:
                if not used[w]: p[v]=w; used[w]=True; bt_aut(k+1); used[w]=False
        bt_aut(0)
        vertex_to_port = {}
        canon_dealers = []
        for v in range(8):
            if v in vertex_to_port: continue
            pid = len(ports)
            p_local = len(canon_dealers)
            canon_dealers.append(v)
            # Map every w in orbit of v with an explicit aut g s.t. g[w] == v
            for g in auts:
                # find w with g[w] == v (or g[v] == w)
                w = g[v]
                if w not in vertex_to_port:
                    # inverse perm maps w -> v
                    inv_g = [0]*8
                    for i, gi in enumerate(g): inv_g[gi] = i
                    vertex_to_port[w] = {"port_id": pid, "dealer_rep": v, "aut_to_rep": inv_g}
            # Build minimal qualified sets with dealer v relabeled to 0
            perm = [v] + [u for u in range(8) if u != v]
            inv_p = {u: i for i, u in enumerate(perm)}
            ch_rel = {apply_perm(m, [inv_p[u] for u in range(8)]) for m in ms}
            mq3 = [frozenset(u for u in range(1,8) if (m>>u)&1) for m in ch_rel if (m & 1)]
            forb4 = {frozenset(u for u in range(1,8) if (m>>u)&1) for m in ch_rel if not (m & 1)}
            mq = list(mq3)
            for s in itertools.combinations(range(1,8), 4):
                fs = frozenset(s)
                if not any(q.issubset(fs) for q in mq3) and fs not in forb4: mq.append(fs)
            mq_strs = ["".join(str(u) for u in sorted(q)) for q in mq]
            ports.append({
                "port_id": pid, "matroid_id": mid, "local_port_idx": p_local,
                "dealer": v, "n_ch": len(ms), "ch_rel": sorted(ch_rel),
                "inv_p": inv_p, "mq_strs": mq_strs
            })
        matroid_records.append({
            "matroid_id": mid, "n_ch": len(ms), "ch_masks": sorted(ms),
            "aut_order": len(auts), "canon_dealers": canon_dealers,
            "vertex_map": {str(w): vertex_to_port[w] for w in range(8)}
        })
    assert len(ports) == 142
    return labeled_maps, matroid_records, ports

def find_v5_embeddings(ch_rel_set):
    embs = []
    for p0 in itertools.combinations(range(8), 2):
        m0 = (1<<p0[0])|(1<<p0[1])
        rem1 = [x for x in range(8) if x not in p0]
        for p3 in itertools.combinations(rem1, 2):
            if p3 < p0: continue
            m3 = (1<<p3[0])|(1<<p3[1])
            if (m0 | m3) in ch_rel_set: continue
            rem2 = [x for x in rem1 if x not in p3]
            for p1 in itertools.combinations(rem2, 2):
                p2 = tuple(x for x in rem2 if x not in p1)
                if p2 < p1: continue
                m1 = (1<<p1[0])|(1<<p1[1]); m2 = (1<<p2[0])|(1<<p2[1])
                if all((a|b) in ch_rel_set for a,b in [(m0,m1),(m0,m2),(m1,m2),(m1,m3),(m2,m3)]):
                    embs.append((list(p0), list(p3), list(p1), list(p2)))
    return embs

def extract_one_port(port):
    pid = port["port_id"]; mid = port["matroid_id"]; mq_strs = port["mq_strs"]
    ch_rel_set = set(port["ch_rel"])
    p12 = list(range(12)); p12[8],p12[9],p12[10],p12[11] = 10,11,8,9
    embs = find_v5_embeddings(ch_rel_set)
    # Strategy:
    #   1) Try 2-copy lumped 2c(P0,P3|P1P2) across all V5 embeddings!
    #      Pick the FIRST one that gives R >= 53/47! (Fastest, smallest certificate!)
    #   2) If none of the 2c blocks hits >= 53/47, try 1c(P0,P3|P1P2) + pruned conditional ZY(cp | other_d, a, b)!
    chosen_specs = None; chosen_val = 0.0; chosen_tag = ""

    def quick_val(specs):
        lp = build_lp(f"M{mid}P{pid}", mq_strs, specs)
        c = np.zeros(lp["n_cols"]); c[lp["R_col"]] = 1.0
        res = linprog(c, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                      A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                      bounds=[(0.0, None)]*lp["n_cols"], method="highs-ipm",
                      options={"ipm_optimality_tolerance": 1e-10})
        return (res.fun if res.status == 0 else -1.0), lp

    best_lp = None
    # Pass 1: 2c(P0,P3|P1P2) across V5 embeddings (prefer embedding where dealer 0 in P0 or P3!)
    embs_sorted = sorted(embs, key=lambda e: 0 if (0 in e[0] or 0 in e[1]) else 1)
    for eidx, (P0, P3, P1, P2) in enumerate(embs_sorted):
        m0 = (1<<P0[0])|(1<<P0[1]); m3 = (1<<P3[0])|(1<<P3[1])
        z12 = sorted(P1 + P2)
        specs = [([([m0, m3], z12), ([m0, m3], z12)], [p12])]
        v, lp = quick_val(specs)
        if v > chosen_val + 1e-7:
            chosen_val = v; chosen_specs = specs; best_lp = lp; chosen_tag = f"2c_emb{eidx}"
        if chosen_val >= 53/47 - 1e-6:
            break

    # Pass 2: Pruned conditional-Ingleton coupling 1c(P0,P3|P1P2) + ZY(cp | other_d, a, b)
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
                    v, lp = quick_val(specs)
                    if v > chosen_val + 1e-7:
                        chosen_val = v; chosen_specs = specs; best_lp = lp; chosen_tag = f"prunedZY_emb{eidx}"
                    if chosen_val >= 53/47 - 1e-6:
                        break
                if chosen_val >= 53/47 - 1e-6: break
            if chosen_val >= 53/47 - 1e-6: break

    assert chosen_val >= 53/47 - 1e-6, f"Port {pid} (M#{mid}) failed to reach 53/47! got {chosen_val}"
    frac = Fraction(chosen_val).limit_denominator(10000)
    assert frac >= Fraction(53, 47), f"Port {pid}: frac {frac} < 53/47!"
    dual = exact_dual(best_lp, frac.numerator, frac.denominator, f"P{pid}_{chosen_tag}")
    # Convert specs to JSON-serializable format
    blocks_json = [{"steps": [[list(sb), list(cv)] for sb, cv in st], "extra_perms": ep} for st, ep in chosen_specs]
    return {
        "port_id": pid, "matroid_id": mid, "local_port_idx": port["local_port_idx"],
        "dealer": port["dealer"], "n_ch": port["n_ch"], "mq_strs": mq_strs,
        "aut_order": len(best_lp["g8"]), "tag": chosen_tag,
        "bound": [frac.numerator, frac.denominator],
        "blocks": blocks_json, "dual": dual
    }

if __name__ == "__main__":
    t0 = time.time()
    labeled_maps, matroid_records, ports = enumerate_39_and_142()
    cls_path = os.path.join(OUT_DIR, "classification_39_142.json")
    with open(cls_path, "w") as fh:
        json.dump({
            "n_labeled_v5_extensions": len(labeled_maps),
            "n_matroid_classes": len(matroid_records),
            "n_canonical_ports": len(ports),
            "matroids": matroid_records,
            "labeled_to_class": labeled_maps,
        }, fh, separators=(",", ":"))
    print(f"Saved classification_39_142.json ({os.path.getsize(cls_path)//1024} KB) in {time.time()-t0:.2f}s", flush=True)

    print(f"Extracting EXACT ZERO-SLACK INTEGER FARKAS DUALS for ALL 142 ports (8 workers)...", flush=True)
    all_certs = []
    with ProcessPoolExecutor(max_workers=8) as ex:
        for res in ex.map(extract_one_port, ports):
            all_certs.append(res)
            if len(all_certs) % 20 == 0 or len(all_certs) == 142:
                print(f"  Progress: {len(all_certs)}/142 certified ({time.time()-t0:.1f}s)", flush=True)
    all_certs.sort(key=lambda x: x["port_id"])
    # Save ALL 142 certificates!
    out_path = os.path.join(OUT_DIR, "universal_142_duals.json")
    with open(out_path, "w") as fh:
        json.dump(all_certs, fh, separators=(",", ":"))
    bounds_cnt = Counter(f"{c['bound'][0]}/{c['bound'][1]}" for c in all_certs)
    min_b = min(Fraction(c["bound"][0], c["bound"][1]) for c in all_certs)
    max_s = max(len(c["dual"]["S"]) for c in all_certs)
    tot_w = sum(len(c["dual"]["W"]) for c in all_certs)
    print(f"\n=== ALL 142/142 UNIVERSAL CERTIFICATES EXTRACTED IN {time.time()-t0:.1f}s ===", flush=True)
    print(f"  File: {out_path} ({os.path.getsize(out_path)//1024} KB)", flush=True)
    print(f"  Global minimum certified bound: {min_b} = {float(min_b):.10f} (target 53/47 = {53/47:.10f})", flush=True)
    print(f"  Max slack |S| across all 142 certs: {max_s} | Total |W| across 142 certs: {tot_w}", flush=True)
    print(f"  Bound distribution: {dict(bounds_cnt)}", flush=True)