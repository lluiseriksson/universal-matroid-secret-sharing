#!/usr/bin/env python3
"""
Exact integer strong-duality certificate extractor for:
  - Dual Vamos V* (53/47 world record, catalytic solo=1, RM=9/8, and all 13 Goldilocks pruning barriers)
  - Fhat (144/125 world record, solo B_G=23/20, solo B_sec=8/7, Ingleton equalization -68/125)
Zero exchangeability axioms, standard G_8 orbits, FLINT exact rational linear algebra.
"""
import itertools, json, math, os, time
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import flint

OUT_DIR = "/srv/work/pc-main/scout-c74/universal-matroid-ss/certificates"
os.makedirs(OUT_DIR, exist_ok=True)

def lcm_list(vals):
    L = 1
    for v in vals: L = math.lcm(L, v)
    return L

def apply_perm(m, p):
    r = 0; x = m
    while x:
        lb = x & -x; r |= (1 << p[lb.bit_length() - 1]); x ^= lb
    return r

def get_aut_group(mq_strs):
    mq = {frozenset(int(c) for c in s) for s in mq_strs}
    auts = []
    for p in itertools.permutations(range(1, 8)):
        full = (0,) + p
        if all(frozenset(full[x] for x in q) in mq for q in mq):
            auts.append(full)
    return sorted(auts), [sum(1 << int(c) for c in s) for s in mq_strs]

def build_base(mq_strs):
    g8, mq_masks = get_aut_group(mq_strs)
    base_orb = [-1]*256; base_reps = []; n_bo = 0
    for m in range(1, 256):
        if base_orb[m] != -1: continue
        oid = n_bo; n_bo += 1; base_reps.append(m)
        for g in g8:
            base_orb[apply_perm(m, g)] = oid
    return g8, mq_masks, base_orb, base_reps, n_bo

def build_block(g8, base_orb, steps, extra_perms=None):
    n_vars = 8 + sum(len(s[0]) for s in steps)
    valid_perms = []
    for g in g8:
        ext = list(g); ok = True; cur = 8
        for src_blocks, cond_vars in steps:
            if set(g[v] for v in cond_vars) != set(cond_vars): ok = False; break
            imgs = [apply_perm(b, ext) for b in src_blocks]
            if not all(im in src_blocks for im in imgs): ok = False; break
            for im in imgs: ext.append(cur + src_blocks.index(im))
            cur += len(src_blocks)
        if ok: valid_perms.append(tuple(ext))
    if extra_perms:
        for ep in extra_perms: valid_perms.append(tuple(ep))
    group = {tuple(range(n_vars))}; q = [tuple(range(n_vars))]
    while q:
        g = q.pop()
        for p in valid_perms:
            ng = tuple(p[g[i]] for i in range(n_vars))
            if ng not in group: group.add(ng); q.append(ng)
    group = sorted(group)
    N = 1 << n_vars
    orb = [-1]*N; reps = []; n_orb = 0
    for m in range(1, N):
        if orb[m] != -1: continue
        oid = n_orb; n_orb += 1; reps.append(m)
        for g in group: orb[apply_perm(m, g)] = oid
    def mk_eq(terms):
        d = {}
        for mask, coeff in terms:
            if mask == 0: continue
            o = orb[mask]; d[o] = d.get(o, 0) + coeff
        return tuple(sorted((k, v) for k, v in d.items() if v != 0))
    ub_list = []; ub_seen = set(); all_m = N - 1
    for i in range(n_vars):
        o1, o2 = orb[all_m ^ (1<<i)], orb[all_m]
        if o1 != o2:
            items = tuple(sorted([(o1, 1), (o2, -1)]))
            if items not in ub_seen:
                ub_seen.add(items)
                ub_list.append((items, {"kind": "mono", "i": i, "m1": all_m ^ (1<<i), "m2": all_m}))
    for i in range(n_vars):
        bi = 1 << i
        for j in range(i+1, n_vars):
            bj = 1 << j; bij = bi | bj; rem = all_m ^ bij; A = rem
            while True:
                oa, oai, oaj, oaij = orb[A], orb[A|bi], orb[A|bj], orb[A|bij]
                d = {}
                if oa != -1: d[oa] = d.get(oa, 0) + 1
                d[oaij] = d.get(oaij, 0) + 1
                d[oai] = d.get(oai, 0) - 1
                d[oaj] = d.get(oaj, 0) - 1
                items = tuple(sorted((k, v) for k, v in d.items() if v != 0))
                if items and items not in ub_seen:
                    ub_seen.add(items)
                    ub_list.append((items, {"kind": "submod", "i": i, "j": j, "A": A}))
                if A == 0: break
                A = (A - 1) & rem
    # PURE Copy Lemma: marginal identity + CI ONLY (ZERO exchangeability!)
    eq_list = []; eq_seen = set(); cur = 8
    for sidx, (src_blocks, cond_vars) in enumerate(steps):
        nb = len(src_blocks); new_vars = list(range(cur, cur+nb)); nc = len(cond_vars)
        for sc in range(1 << nc):
            bm = sum((1 << cond_vars[k]) for k in range(nc) if (sc >> k) & 1)
            for s1 in range(1, 1 << nb):
                m1 = bm; m2 = bm
                for k in range(nb):
                    if (s1 >> k) & 1: m1 |= (1 << new_vars[k]); m2 |= src_blocks[k]
                items = mk_eq([(m1, 1), (m2, -1)])
                if items and items not in eq_seen:
                    eq_seen.add(items)
                    eq_list.append((items, {"kind": "copy_marg", "step": sidx, "s_mask": s1, "w_mask": bm, "m1": m1, "m2": m2}))
        prev_all = (1 << cur) - 1; new_all = sum(1 << v for v in new_vars); cond_all = sum(1 << v for v in cond_vars)
        ci = mk_eq([(prev_all|new_all, 1), (cond_all, 1), (prev_all, -1), (new_all|cond_all, -1)])
        if ci and ci not in eq_seen:
            eq_seen.add(ci)
            eq_list.append((ci, {"kind": "copy_ci", "step": sidx, "prev": prev_all, "new": new_all, "cond": cond_all}))
        cur += nb
    coup_list = []; coup_seen = set()
    for m in range(1, 256):
        pair = (orb[m], base_orb[m])
        if pair not in coup_seen:
            coup_seen.add(pair); coup_list.append((pair, m))
    return {"n_orb": n_orb, "ub_list": ub_list, "eq_list": eq_list, "coup_list": coup_list,
            "group": group, "orb": orb, "reps": reps, "n_vars": n_vars, "steps": steps, "extra_perms": extra_perms}

def build_lp(name, mq_strs, block_specs):
    g8, mq_masks, base_orb, base_reps, n_bo = build_base(mq_strs)
    blocks = [build_block(g8, base_orb, st, ep) for st, ep in block_specs]
    R_col = n_bo; offs = []; cur = n_bo + 1
    for blk in blocks: offs.append(cur); cur += blk["n_orb"]
    n_cols = cur
    ub_rows = []; ub_meta = []
    sb_seen = set()
    for k in range(1, 8):
        ok = base_orb[1 << k]
        if ok not in sb_seen:
            sb_seen.add(ok)
            ub_rows.append(((ok, 1), (R_col, -1)))
            ub_meta.append({"blk": -1, "kind": "share_bound", "party": k})
    eq_rows = [((base_orb[1], 1),)]
    eq_meta = [{"blk": -1, "kind": "norm"}]
    eq_rhs = [1.0]; eq_seen = set()
    o0 = base_orb[1]
    for m7 in range(1, 128):
        mv = m7 << 1; mv0 = mv | 1; ov, ov0 = base_orb[mv], base_orb[mv0]
        is_q = any((mv & qm) == qm for qm in mq_masks)
        d = {ov0: 1, ov: -1} if ov0 != ov else {}
        if not is_q: d[o0] = d.get(o0, 0) - 1
        items = tuple(sorted((k, v) for k, v in d.items() if v != 0))
        if items and items not in eq_seen:
            eq_seen.add(items); eq_rows.append(items); eq_rhs.append(0.0)
            eq_meta.append({"blk": -1, "kind": "auth" if is_q else "unauth", "V": mv})
    for bidx, (blk, off) in enumerate(zip(blocks, offs)):
        for items, meta in blk["ub_list"]:
            ub_rows.append(tuple((off+c, v) for c, v in items))
            m2 = dict(meta); m2["blk"] = bidx; ub_meta.append(m2)
        for items, meta in blk["eq_list"]:
            eq_rows.append(tuple((off+c, v) for c, v in items)); eq_rhs.append(0.0)
            m2 = dict(meta); m2["blk"] = bidx; eq_meta.append(m2)
        for (lo, bo), m8 in blk["coup_list"]:
            eq_rows.append(((off+lo, 1), (bo, -1))); eq_rhs.append(0.0)
            eq_meta.append({"blk": bidx, "kind": "couple", "m8": m8})
    ru, cu, du = [], [], []
    for r, items in enumerate(ub_rows):
        for col, val in items: ru.append(r); cu.append(col); du.append(float(val))
    A_ub = coo_matrix((du, (ru, cu)), shape=(len(ub_rows), n_cols)).tocsr()
    re_, ce, de = [], [], []
    for r, items in enumerate(eq_rows):
        for col, val in items: re_.append(r); ce.append(col); de.append(float(val))
    A_eq = coo_matrix((de, (re_, ce)), shape=(len(eq_rows), n_cols)).tocsr()
    return {
        "name": name, "mq_strs": mq_strs, "g8": g8, "mq_masks": mq_masks,
        "base_orb": base_orb, "base_reps": base_reps, "n_bo": n_bo,
        "R_col": R_col, "offs": offs, "n_cols": n_cols, "blocks": blocks,
        "ub_rows": ub_rows, "ub_meta": ub_meta, "eq_rows": eq_rows, "eq_meta": eq_meta,
        "eq_rhs": eq_rhs, "A_ub": A_ub, "A_eq": A_eq
    }

def exact_dual(lp, target_num, target_den, label=""):
    t0 = time.time()
    n_cols = lp["n_cols"]; R_col = lp["R_col"]; o0 = lp["base_orb"][1]
    c = np.zeros(n_cols); c[R_col] = 1.0
    res = linprog(c, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                  A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                  bounds=[(0.0, None)]*n_cols, method="highs-ipm",
                  options={"ipm_optimality_tolerance": 1e-11})
    assert res.status == 0 and abs(res.fun - target_num / target_den) < 1e-7, f"{lp['name']} {label}: {res.fun} vs {target_num}/{target_den}"
    w_init = -res.ineqlin.marginals
    ub_act_idx = [i for i in range(len(lp["ub_rows"])) if w_init[i] > 1e-9]
    for i in range(len(lp["ub_rows"])):
        if lp["ub_meta"][i]["kind"] == "share_bound" and i not in ub_act_idx:
            ub_act_idx.append(i)
    ub_act_idx = sorted(set(ub_act_idx))
    eq_act_idx = list(range(1, len(lp["eq_rows"])))
    nu = len(ub_act_idx); ne = len(eq_act_idx)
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
    res_d = linprog(c_d, A_eq=A_d, b_eq=b_d, bounds=[(0.0, None)]*n_dvars, method="highs-ds")
    assert res_d.status == 0, f"Dual L1 LP failed: {res_d.message}"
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
    bad = check_rat(W_f, U_f, S_f)
    if bad:
        # Exact FLINT rref solve on sparse support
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
            assert p < nv, f"Inconsistent FLINT system at row {r}!"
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
        bad = check_rat(W_f, U_f, S_f)
        assert len(bad) == 0, f"FLINT dual residual non-zero on {len(bad)} cols!"

    assert all(v > 0 for v in W_f.values()), "Negative W multiplier!"
    assert all(v > 0 for v in S_f.values()), "Negative S slack!"
    all_dens = [target_den] + [v.denominator for v in W_f.values()] + [v.denominator for v in U_f.values()] + [v.denominator for v in S_f.values()]
    scale = lcm_list(all_dens)
    assert (scale * target_num) % target_den == 0
    rhs_int = (scale * target_num) // target_den
    W_int = [[ri, int(fv * scale), lp["ub_meta"][ri]] for ri, fv in sorted(W_f.items())]
    U_int = [[rj, int(fv * scale), lp["eq_meta"][rj]] for rj, fv in sorted(U_f.items())]
    S_int = [[col, int(fv * scale)] for col, fv in sorted(S_f.items())]
    # Final pure-integer verification
    acc = [0]*n_cols
    acc[R_col] += scale; acc[o0] -= rhs_int
    for ri, wv, _ in W_int:
        for col, val in lp["ub_rows"][ri]: acc[col] += wv * val
    for rj, uv, _ in U_int:
        for col, val in lp["eq_rows"][rj]: acc[col] -= uv * val
    for col, sv in S_int: acc[col] -= sv
    assert all(v == 0 for v in acc), "Integer Farkas identity FAILED!"
    print(f"  [DUAL {lp['name']} {label}] ({time.time()-t0:.2f}s) EXACT {target_num}/{target_den} | scale={scale} |W|={len(W_int)} |U|={len(U_int)} |S|={len(S_int)}", flush=True)
    return {
        "label": label, "target_num": target_num, "target_den": target_den,
        "scale": scale, "rhs_int": rhs_int, "W": W_int, "U": U_int, "S": S_int,
        "n_cols": n_cols, "n_ub": len(lp["ub_rows"]), "n_eq": len(lp["eq_rows"])
    }

def exact_primal(lp, exp_num, exp_den, label=""):
    t0 = time.time()
    n_cols = lp["n_cols"]; R_col = lp["R_col"]; o0 = lp["base_orb"][1]
    c = np.zeros(n_cols); c[R_col] = 1.0
    for polish in (False, True):
        c_use = c if not polish else (np.ones(n_cols)*1e-3)
        if polish: c_use[R_col] = 100.0
        res = linprog(c_use, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                      A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                      bounds=[(0.0, None)]*n_cols, method="highs-ipm",
                      options={"ipm_optimality_tolerance": 1e-11})
        assert res.status == 0 and abs(res.x[R_col] - exp_num/exp_den) < 1e-7
        x_num = res.x
        for max_den in (1000, 10000, 100000, 1000000, 10000000):
            x_rat = [Fraction(float(v)).limit_denominator(max_den) for v in x_num]
            if x_rat[R_col] != Fraction(exp_num, exp_den) or x_rat[o0] != 1: continue
            if any(v < 0 for v in x_rat): continue
            if not all(sum(x_rat[col]*val for col, val in it) == int(rhs) for it, rhs in zip(lp["eq_rows"], lp["eq_rhs"])): continue
            if not all(sum(x_rat[col]*val for col, val in it) <= 0 for it in lp["ub_rows"]): continue
            L = lcm_list([f.denominator for f in x_rat])
            x_int = [int(f * L) for f in x_rat]
            print(f"  [PRIMAL {lp['name']} {label}] ({time.time()-t0:.2f}s) EXACT {x_int[R_col]}/{L} = {exp_num}/{exp_den} (L={L}, cols={n_cols})", flush=True)
            return {"label": label, "exp_num": exp_num, "exp_den": exp_den, "denom": L, "x_int": x_int}
    raise RuntimeError(f"Could not rationalize primal for {lp['name']} {label}")

if __name__ == "__main__":
    # ================= 1. DUAL VAMOS V* (V1) =================
    mq1 = [frozenset([1,2,3]), frozenset([1,4,5]), frozenset([1,6,7])]
    forb1 = {frozenset([2,3,4,5]), frozenset([4,5,6,7])}
    for s in itertools.combinations(range(1, 8), 4):
        fs = frozenset(s)
        if not any(q.issubset(fs) for q in mq1) and fs not in forb1: mq1.append(fs)
    v1_strs = ["".join(str(x) for x in sorted(q)) for q in mq1]
    p12 = list(range(12)); p12[8],p12[9],p12[10],p12[11] = 10,11,8,9
    P1=(1<<2)|(1<<3); P3=(1<<6)|(1<<7)

    b_uncond_spec = ([([1<<2,1<<3,1<<6,1<<7], [0,1,4,5])], None)
    b_2c_spec     = ([([P1,P3],[0,1,4,5]), ([P1,P3],[0,1,4,5])], [p12])
    b_cond_spec   = ([([1<<6,1<<7], [1,2,4])], None)

    print("=== EXTRACTING V* (DUAL VAMOS) COMPLETE STRONG-DUALITY & GOLDILOCKS CERTIFICATES ===", flush=True)
    lp_vs_coup = build_lp("V*", v1_strs, [b_uncond_spec, b_cond_spec])
    lp_vs_unc  = build_lp("V*", v1_strs, [b_uncond_spec])
    lp_vs_2c   = build_lp("V*", v1_strs, [b_2c_spec])
    lp_vs_rm   = build_lp("V*", v1_strs, [b_uncond_spec, b_2c_spec])
    lp_vs_cond = build_lp("V*", v1_strs, [b_cond_spec])

    cert_vstar = {
        "name": "V*",
        "mq_strs": v1_strs,
        "standing_record": [9, 8],
        "new_record": [53, 47],
        "blocks_coupled": [
            {"steps": [[[1<<2,1<<3,1<<6,1<<7], [0,1,4,5]]], "extra_perms": None},
            {"steps": [[[1<<6,1<<7], [1,2,4]]], "extra_perms": None},
        ],
        "block_2c": {"steps": [[[P1,P3],[0,1,4,5]], [[P1,P3],[0,1,4,5]]], "extra_perms": [p12]},
        "dual_coupled": exact_dual(lp_vs_coup, 53, 47, "coupled_53_47"),
        "primal_coupled": exact_primal(lp_vs_coup, 53, 47, "coupled_53_47"),
        "dual_solo_uncond": exact_dual(lp_vs_unc, 9, 8, "solo_uncond_9_8"),
        "primal_solo_uncond": exact_primal(lp_vs_unc, 9, 8, "solo_uncond_9_8"),
        "dual_solo_2c": exact_dual(lp_vs_2c, 9, 8, "solo_2c_9_8"),
        "primal_solo_2c": exact_primal(lp_vs_2c, 9, 8, "solo_2c_9_8"),
        "primal_rm_saturated": exact_primal(lp_vs_rm, 9, 8, "RM_saturated_9_8"),
        "primal_solo_cond_catalytic": exact_primal(lp_vs_cond, 1, 1, "solo_cond_catalytic_1"),
        "goldilocks_barriers": [],
    }
    # Extract ALL 13 Goldilocks Conditioning-Set Pruning Barriers (6 proper subsets + 7 proper supersets of {1,2,4} in {0..5})!
    barriers_Z = [
        [1,2], [1,4], [2,4], [1], [2], [4],
        [0,1,2,4], [1,2,3,4], [1,2,4,5], [0,1,2,3,4], [0,1,2,4,5], [1,2,3,4,5], [0,1,2,3,4,5]
    ]
    for Z in barriers_Z:
        bz_spec = ([([1<<6,1<<7], Z)], None)
        lp_z = build_lp("V*", v1_strs, [b_uncond_spec, bz_spec])
        pr = exact_primal(lp_z, 9, 8, f"barrier_Z_{''.join(map(str,Z))}")
        cert_vstar["goldilocks_barriers"].append({"Z": Z, "primal": pr})

    with open(os.path.join(OUT_DIR, "cert_Vstar.json"), "w") as fh:
        json.dump(cert_vstar, fh, separators=(",", ":"))
    print(f"Saved cert_Vstar.json ({os.path.getsize(os.path.join(OUT_DIR, 'cert_Vstar.json'))//1024} KB)", flush=True)

    # ================= 2. Fhat (144/125 WORLD RECORD) =================
    fh_strs = ["123","145","167","246","257","347","1256","1356","2356","3456","3567"]
    b_g_spec   = ([([1<<0,1<<4],[1,3,5,7]), ([1<<1,1<<4],[2,3,6,7])], None)
    b_sec_spec = ([([1<<0,1<<5,1<<3,1<<6],[1,4,2,7])], None)

    print("\n=== EXTRACTING Fhat COMPLETE STRONG-DUALITY CERTIFICATES ===", flush=True)
    lp_fh_coup = build_lp("Fhat", fh_strs, [b_g_spec, b_sec_spec])
    lp_fh_g    = build_lp("Fhat", fh_strs, [b_g_spec])
    lp_fh_sec  = build_lp("Fhat", fh_strs, [b_sec_spec])

    cert_fhat = {
        "name": "Fhat",
        "mq_strs": fh_strs,
        "standing_record": [38, 33], "standing_record_gurpinar": [23, 20],
        "new_record": [144, 125],
        "blocks_coupled": [
            {"steps": [[[1<<0,1<<4],[1,3,5,7]], [[1<<1,1<<4],[2,3,6,7]]], "extra_perms": None},
            {"steps": [[[1<<0,1<<5,1<<3,1<<6],[1,4,2,7]]], "extra_perms": None},
        ],
        "dual_coupled": exact_dual(lp_fh_coup, 144, 125, "coupled_144_125"),
        "primal_coupled": exact_primal(lp_fh_coup, 144, 125, "coupled_144_125"),
        "dual_solo_BG": exact_dual(lp_fh_g, 23, 20, "solo_BG_23_20"),
        "primal_solo_BG": exact_primal(lp_fh_g, 23, 20, "solo_BG_23_20"),
        "dual_solo_Bsec": exact_dual(lp_fh_sec, 8, 7, "solo_Bsec_8_7"),
        "primal_solo_Bsec": exact_primal(lp_fh_sec, 8, 7, "solo_Bsec_8_7"),
    }
    # Verify exact Ingleton equalization on primal_coupled!
    pc = cert_fhat["primal_coupled"]
    bo = lp_fh_coup["base_orb"]; L = pc["denom"]; xi = pc["x_int"]
    def Hq(m): return Fraction(xi[bo[m]], L)
    def Ing(a, b, c, d):
        return -(Hq(a)+Hq(b)-Hq(a|b)) + (Hq(a|c)+Hq(b|c)-Hq(c)-Hq(a|b|c)) + (Hq(a|d)+Hq(b|d)-Hq(d)-Hq(a|b|d)) + (Hq(c)+Hq(d)-Hq(c|d))
    ing1 = Ing((1<<0)|(1<<4), (1<<3)|(1<<7), (1<<1)|(1<<5), (1<<2)|(1<<6))
    ing2 = Ing((1<<1)|(1<<4), (1<<2)|(1<<7), (1<<0)|(1<<5), (1<<3)|(1<<6))
    print(f"  [Fhat EQUALIZATION CHECK] Ing(04,37; 15,26) = {ing1}, Ing(14,27; 05,36) = {ing2}", flush=True)
    cert_fhat["ingleton_equalization"] = {"ing_04_37_15_26": [ing1.numerator, ing1.denominator], "ing_14_27_05_36": [ing2.numerator, ing2.denominator]}

    with open(os.path.join(OUT_DIR, "cert_Fhat.json"), "w") as fh:
        json.dump(cert_fhat, fh, separators=(",", ":"))
    print(f"Saved cert_Fhat.json ({os.path.getsize(os.path.join(OUT_DIR, 'cert_Fhat.json'))//1024} KB)", flush=True)