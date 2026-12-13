#!/usr/bin/env python3
"""
Layer-1 Pure-Stdlib Zero-Float Independent Verifier for:
  1. Exhaustive combinatorial classification of all 39 non-Ingleton 8-point sparse paving matroids
     (70 4-subsets -> 16 V5-compatible candidates -> 743 labeled extensions -> 39 isomorphism classes
     -> 312 vertex-ports -> 142 canonical ports).
  2. Complete strong-duality & Goldilocks Conditioning-Set Pruning certificates for Dual Vamos V*
     (21 exact integer certificates: 53/47 world record, RM=9/8, catalytic solo=1, 13 barriers=9/8).
  3. Complete strong-duality & Ingleton-equalization certificates for Fhat
     (6 exact integer certificates: 144/125 world record, B_G=23/20, B_sec=8/7, Ing=-68/125).
  4. All 142/142 exact zero-slack integer Farkas dual certificates proving sigma(Gamma) >= 53/47
     universally across every port of every minimal non-Ingleton 8-point sparse paving matroid.
  5. Mandatory self-AST zero-float audit + 28 adversarial negative controls.

STRICT ZERO-FLOAT POLICY: pure Python stdlib only, integer/Fraction arithmetic only.
"""
import ast
import itertools
import json
import os
import sys
import time
from fractions import Fraction

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certificates")

# Independently hardcoded canonical access structures and block specifications
EXPECTED_VSTAR_MQ = ['123', '145', '167', '1246', '1247', '1256', '1257', '1346', '1347', '1356', '1357', '2346', '2347', '2356', '2357', '2367', '2456', '2457', '2467', '2567', '3456', '3457', '3467', '3567']
EXPECTED_VSTAR_B_UNCOND = {'steps': [[[4, 8, 64, 128], [0, 1, 4, 5]]], 'extra_perms': None}
EXPECTED_VSTAR_B_COND = {'steps': [[[64, 128], [1, 2, 4]]], 'extra_perms': None}
EXPECTED_VSTAR_B_2C = {'steps': [[[12, 192], [0, 1, 4, 5]], [[12, 192], [0, 1, 4, 5]]], 'extra_perms': [[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9]]}
EXPECTED_GOLDILOCKS_Z = {
    (1, 2), (1, 4), (2, 4), (1,), (2,), (4,),
    (0, 1, 2, 4), (1, 2, 3, 4), (1, 2, 4, 5),
    (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (1, 2, 3, 4, 5),
    (0, 1, 2, 3, 4, 5),
}
EXPECTED_FHAT_MQ = ['123', '145', '167', '246', '257', '347', '1256', '1356', '2356', '3456', '3567']
EXPECTED_FHAT_BG = {'steps': [[[1, 16], [1, 3, 5, 7]], [[2, 16], [2, 3, 6, 7]]], 'extra_perms': None}
EXPECTED_FHAT_BSEC = {'steps': [[[1, 32, 8, 64], [1, 4, 2, 7]]], 'extra_perms': None}



def self_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    float_lits = 0
    float_calls = 0
    truediv_ops = 0
    bad_imports = 0
    banned = {"numpy", "scipy", "sympy", "math", "flint", "mpmath", "decimal", "torch", "cvxpy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            truediv_ops += 1
        elif isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in banned:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned:
                bad_imports += 1
    assert (float_lits, float_calls, truediv_ops, bad_imports) == (0, 0, 0, 0), (
        f"AST ZERO-FLOAT AUDIT FAILED: {(float_lits, float_calls, truediv_ops, bad_imports)}"
    )
    return (float_lits, float_calls, truediv_ops, bad_imports)


def apply_perm(m, p):
    r = 0
    x = m
    while x:
        lb = x & -x
        r |= 1 << p[lb.bit_length() - 1]
        x ^= lb
    return r


def is_perm(p, n):
    return len(p) == n and sorted(p) == list(range(n))


def get_aut_group(mq_strs):
    mq = {frozenset(int(c) for c in s) for s in mq_strs}
    auts = []
    for p in itertools.permutations(range(1, 8)):
        full = (0,) + p
        if all(frozenset(full[x] for x in q) in mq for q in mq):
            auts.append(full)
    return sorted(auts), [sum(1 << int(c) for c in s) for s in mq_strs]


def build_base_orbits(mq_strs):
    g8, mq_masks = get_aut_group(mq_strs)
    base_orb = [-1] * 256
    n_bo = 0
    for m in range(1, 256):
        if base_orb[m] != -1:
            continue
        oid = n_bo
        n_bo += 1
        for g in g8:
            base_orb[apply_perm(m, g)] = oid
    return g8, mq_masks, base_orb, n_bo


def build_block_rows(g8, base_orb, steps, extra_perms):
    n_vars = 8 + sum(len(s[0]) for s in steps)
    valid_perms = []
    for g in g8:
        ext = list(g)
        ok = True
        cur = 8
        for src_blocks, cond_vars in steps:
            if set(ext[v] for v in cond_vars) != set(cond_vars):
                ok = False
                break
            imgs = [apply_perm(b, ext) for b in src_blocks]
            if not all(im in src_blocks for im in imgs):
                ok = False
                break
            for im in imgs:
                ext.append(cur + src_blocks.index(im))
            cur += len(src_blocks)
        if ok:
            valid_perms.append(tuple(ext))
    if extra_perms:
        # Verify each extra_perm is a valid copy-swap symmetry of identical consecutive steps!
        for ep in extra_perms:
            assert is_perm(ep, n_vars) and list(ep[:8]) == list(range(8))
            assert len(steps) == 2 and steps[0] == steps[1]
            nb = len(steps[0][0])
            expected = list(range(8)) + list(range(8 + nb, 8 + 2 * nb)) + list(range(8, 8 + nb))
            assert list(ep) == expected, "Invalid extra_perm!"
            valid_perms.append(tuple(ep))
    group = {tuple(range(n_vars))}
    q = [tuple(range(n_vars))]
    while q:
        g = q.pop()
        for p in valid_perms:
            ng = tuple(p[g[i]] for i in range(n_vars))
            if ng not in group:
                group.add(ng)
                q.append(ng)
    group = sorted(group)
    N = 1 << n_vars
    orb = [-1] * N
    n_orb = 0
    for m in range(1, N):
        if orb[m] != -1:
            continue
        oid = n_orb
        n_orb += 1
        for g in group:
            orb[apply_perm(m, g)] = oid

    def mk_eq(terms):
        d = {}
        for mask, coeff in terms:
            if mask == 0:
                continue
            o = orb[mask]
            d[o] = d.get(o, 0) + coeff
        return tuple(sorted((k, v) for k, v in d.items() if v != 0))

    ub_rows = []
    ub_seen = set()
    all_m = N - 1
    for i in range(n_vars):
        o1, o2 = orb[all_m ^ (1 << i)], orb[all_m]
        if o1 != o2:
            it = tuple(sorted([(o1, 1), (o2, -1)]))
            if it not in ub_seen:
                ub_seen.add(it)
                ub_rows.append(it)
    for i in range(n_vars):
        bi = 1 << i
        for j in range(i + 1, n_vars):
            bj = 1 << j
            bij = bi | bj
            rem = all_m ^ bij
            A = rem
            while True:
                oa, oai, oaj, oaij = orb[A], orb[A | bi], orb[A | bj], orb[A | bij]
                d = {}
                if oa != -1:
                    d[oa] = d.get(oa, 0) + 1
                d[oaij] = d.get(oaij, 0) + 1
                d[oai] = d.get(oai, 0) - 1
                d[oaj] = d.get(oaj, 0) - 1
                it = tuple(sorted((k, v) for k, v in d.items() if v != 0))
                if it and it not in ub_seen:
                    ub_seen.add(it)
                    ub_rows.append(it)
                if A == 0:
                    break
                A = (A - 1) & rem

    # Pure Copy Lemma: marginal identity + CI ONLY (ZERO exchangeability!)
    eq_rows = []
    eq_seen = set()
    cur = 8
    for src_blocks, cond_vars in steps:
        nb = len(src_blocks)
        new_vars = list(range(cur, cur + nb))
        nc = len(cond_vars)
        for sc in range(1 << nc):
            bm = sum((1 << cond_vars[k]) for k in range(nc) if (sc >> k) & 1)
            for s1 in range(1, 1 << nb):
                m1 = bm
                m2 = bm
                for k in range(nb):
                    if (s1 >> k) & 1:
                        m1 |= 1 << new_vars[k]
                        m2 |= src_blocks[k]
                it = mk_eq([(m1, 1), (m2, -1)])
                if it and it not in eq_seen:
                    eq_seen.add(it)
                    eq_rows.append(it)
        prev_all = (1 << cur) - 1
        new_all = sum(1 << v for v in new_vars)
        cond_all = sum(1 << v for v in cond_vars)
        ci = mk_eq([(prev_all | new_all, 1), (cond_all, 1), (prev_all, -1), (new_all | cond_all, -1)])
        if ci and ci not in eq_seen:
            eq_seen.add(ci)
            eq_rows.append(ci)
        cur += nb
    coups = []
    cseen = set()
    for m in range(1, 256):
        pair = (orb[m], base_orb[m])
        if pair not in cseen:
            cseen.add(pair)
            coups.append(pair)
    return n_orb, ub_rows, eq_rows, coups


def assemble_lp_rows(mq_strs, block_specs):
    g8, mq_masks, base_orb, n_bo = build_base_orbits(mq_strs)
    blocks = [build_block_rows(g8, base_orb, b["steps"], b.get("extra_perms")) for b in block_specs]
    R_col = n_bo
    offs = []
    cur = n_bo + 1
    for blk in blocks:
        offs.append(cur)
        cur += blk[0]
    n_cols = cur
    ub_rows = []
    sb_seen = set()
    for k in range(1, 8):
        ok = base_orb[1 << k]
        if ok not in sb_seen:
            sb_seen.add(ok)
            ub_rows.append(((ok, 1), (R_col, -1)))
    o0 = base_orb[1]
    eq_rows = [((o0, 1),)]
    eq_rhs = [1]
    eq_seen = set()
    for m7 in range(1, 128):
        mv = m7 << 1
        mv0 = mv | 1
        ov, ov0 = base_orb[mv], base_orb[mv0]
        is_q = any((mv & qm) == qm for qm in mq_masks)
        d = {ov0: 1, ov: -1} if ov0 != ov else {}
        if not is_q:
            d[o0] = d.get(o0, 0) - 1
        it = tuple(sorted((k, v) for k, v in d.items() if v != 0))
        if it and it not in eq_seen:
            eq_seen.add(it)
            eq_rows.append(it)
            eq_rhs.append(0)
    for blk, off in zip(blocks, offs):
        _, ubs, eqs, coups = blk
        for it in ubs:
            ub_rows.append(tuple((off + c, v) for c, v in it))
        for it in eqs:
            eq_rows.append(tuple((off + c, v) for c, v in it))
            eq_rhs.append(0)
        for lo, bo in coups:
            eq_rows.append(((off + lo, 1), (bo, -1)))
            eq_rhs.append(0)
    return base_orb, R_col, o0, n_cols, ub_rows, eq_rows, eq_rhs


def verify_dual_cert(mq_strs, block_specs, dual, assembled=None):
    if assembled is None:
        assembled = assemble_lp_rows(mq_strs, block_specs)
    base_orb, R_col, o0, n_cols, ub_rows, eq_rows, eq_rhs = assembled
    assert dual["n_cols"] == n_cols
    assert dual["n_ub"] == len(ub_rows)
    assert dual["n_eq"] == len(eq_rows)
    scale = int(dual["scale"])
    rhs_int = int(dual["rhs_int"])
    tn = int(dual["target_num"])
    td = int(dual["target_den"])
    assert scale > 0 and td > 0 and tn > 0
    assert scale * tn == rhs_int * td
    acc = [0] * n_cols
    acc[R_col] += scale
    acc[o0] -= rhs_int
    for ri, wv, _ in dual["W"]:
        assert isinstance(wv, int) and wv > 0
        assert 0 <= ri < len(ub_rows)
        for col, val in ub_rows[ri]:
            acc[col] += wv * val
    for rj, uv, _ in dual["U"]:
        assert isinstance(uv, int) and rj >= 1 and rj < len(eq_rows)
        for col, val in eq_rows[rj]:
            acc[col] -= uv * val
    for col, sv in dual["S"]:
        assert isinstance(sv, int) and sv > 0 and 0 <= col < n_cols
        acc[col] -= sv
    assert all(v == 0 for v in acc), "Dual Farkas identity residual non-zero!"
    return True


def verify_primal_cert(mq_strs, block_specs, primal, assembled=None):
    if assembled is None:
        assembled = assemble_lp_rows(mq_strs, block_specs)
    base_orb, R_col, o0, n_cols, ub_rows, eq_rows, eq_rhs = assembled
    L = int(primal["denom"])
    x = primal["x_int"]
    assert L > 0 and len(x) == n_cols
    assert all(isinstance(v, int) and v >= 0 for v in x)
    assert x[o0] == L
    assert x[R_col] * int(primal["exp_den"]) == int(primal["exp_num"]) * L
    for it, rhs in zip(eq_rows, eq_rhs):
        s = sum(x[col] * val for col, val in it)
        assert s == rhs * L, f"Primal eq violated: {s} != {rhs * L}"
    for it in ub_rows:
        s = sum(x[col] * val for col, val in it)
        assert s <= 0, f"Primal ub violated: {s} > 0"
    return True


def verify_classification(cls=None):
    if cls is None:
        with open(os.path.join(CERT_DIR, "classification_39_142.json"), "r", encoding="utf-8") as fh:
            cls = json.load(fh)
    V5 = [frozenset(s) for s in [(0, 1, 2, 3), (0, 1, 4, 5), (2, 3, 4, 5), (2, 3, 6, 7), (4, 5, 6, 7)]]
    FORB = frozenset((0, 1, 6, 7))
    all4 = [frozenset(s) for s in itertools.combinations(range(8), 4)]
    assert len(all4) == 70
    cands = [X for X in all4 if X not in V5 and X != FORB and all(len(X & H) <= 2 for H in V5)]
    assert len(cands) == 16
    compat = [0] * 16
    for i in range(16):
        for j in range(16):
            if i != j and len(cands[i] & cands[j]) <= 2:
                compat[i] |= 1 << j
    cliques = []
    def dfs(idx, cm, am):
        cliques.append(cm)
        m = am
        while m:
            lb = m & -m
            j = lb.bit_length() - 1
            m ^= lb
            if j >= idx:
                dfs(j + 1, cm | (1 << j), am & compat[j])
    dfs(0, 0, (1 << 16) - 1)
    assert len(cliques) == 743
    expected_sets = set()
    v5_masks = [sum(1 << v for v in s) for s in V5]
    cand_masks = [sum(1 << v for v in s) for s in cands]
    for cm in cliques:
        ms = list(v5_masks)
        x = cm
        while x:
            lb = x & -x
            ms.append(cand_masks[lb.bit_length() - 1])
            x ^= lb
        expected_sets.add(tuple(sorted(ms)))
    assert len(expected_sets) == 743

    mats = cls["matroids"]
    assert len(mats) == 39
    canon_sets = [set(m["ch_masks"]) for m in mats]
    # Verify every canonical matroid is a valid sparse paving rank-4 matroid on 8 points!
    for cs in canon_sets:
        c_list = list(cs)
        for i in range(len(c_list)):
            assert bin(c_list[i]).count("1") == 4
            for j in range(i + 1, len(c_list)):
                assert bin(c_list[i] & c_list[j]).count("1") <= 2

    # Verify ALL 743 labeled extensions map surjectively into the 39 canonical matroids via S_8 perms!
    seen_labeled = set()
    for entry in cls["labeled_to_class"]:
        ch = tuple(sorted(entry["ch_masks"]))
        seen_labeled.add(ch)
        cid = entry["class_id"]
        p = entry["perm_to_canon"]
        assert 0 <= cid < 39 and is_perm(p, 8)
        mapped = {apply_perm(m, p) for m in ch}
        assert mapped == canon_sets[cid]
    assert seen_labeled == expected_sets

    # Verify exact pairwise non-isomorphism of all 39 canonical matroids under S_8
    all_s8 = list(itertools.permutations(range(8)))
    canon_sigs = set()
    for mrec in mats:
        cs_list = mrec["ch_masks"]
        sig = min(tuple(sorted(apply_perm(x, p) for x in cs_list)) for p in all_s8)
        assert sig not in canon_sigs, "Duplicate isomorphic matroid in canon39!"
        canon_sigs.add(sig)
    assert len(canon_sigs) == 39

    # Verify ALL 39 * 8 = 312 vertex-ports map consistently into the exact 142 Aut(M)-orbits!
    port_mq_map = {}
    pid_to_canon = {}
    total_exact_orbits = 0
    for mrec in mats:
        mid = mrec["matroid_id"]
        cs = set(mrec["ch_masks"])
        aut_m = [p for p in all_s8 if {apply_perm(x, p) for x in cs} == cs]
        exact_orbs = {min(p[v] for p in aut_m) for v in range(8)}
        total_exact_orbits += len(exact_orbs)
        mat_pids = set()
        for v in range(8):
            vm = mrec["vertex_map"][str(v)]
            g = vm["aut_to_rep"]
            rep = vm["dealer_rep"]
            pid = vm["port_id"]
            assert 0 <= pid < 142 and 0 <= rep < 8
            assert is_perm(g, 8) and g[v] == rep
            assert {apply_perm(m, g) for m in cs} == cs
            if pid in pid_to_canon:
                assert pid_to_canon[pid] == (mid, rep), f"Inconsistent pid {pid}: {pid_to_canon[pid]} vs {(mid, rep)}"
            else:
                pid_to_canon[pid] = (mid, rep)
            mat_pids.add(pid)
            if pid not in port_mq_map:
                # Recompute canonical minimal qualified sets at dealer=rep
                perm = [rep] + [u for u in range(8) if u != rep]
                inv_p = [0] * 8
                for i, u in enumerate(perm):
                    inv_p[u] = i
                ch_rel = {apply_perm(m, inv_p) for m in cs}
                mq3 = [frozenset(u for u in range(1, 8) if (m >> u) & 1) for m in ch_rel if (m & 1)]
                forb4 = {frozenset(u for u in range(1, 8) if (m >> u) & 1) for m in ch_rel if not (m & 1)}
                mq = list(mq3)
                for s in itertools.combinations(range(1, 8), 4):
                    fs = frozenset(s)
                    if not any(q.issubset(fs) for q in mq3) and fs not in forb4:
                        mq.append(fs)
                port_mq_map[pid] = sorted("".join(str(u) for u in sorted(q)) for q in mq)
        assert len(mat_pids) == len(exact_orbs), f"Matroid {mid} orbit count mismatch!"
    assert total_exact_orbits == 142
    assert len(pid_to_canon) == 142 and len(set(pid_to_canon.values())) == 142
    assert len(port_mq_map) == 142
    return port_mq_map



def validate_vstar_specs_and_goldilocks(vstar):
    assert vstar["mq_strs"] == EXPECTED_VSTAR_MQ, "V* mq_strs mismatch!"
    assert vstar["blocks_coupled"] == [EXPECTED_VSTAR_B_UNCOND, EXPECTED_VSTAR_B_COND], "V* blocks_coupled mismatch!"
    assert vstar["block_2c"] == EXPECTED_VSTAR_B_2C, "V* block_2c mismatch!"
    assert len(vstar["goldilocks_barriers"]) == 13, "V* goldilocks_barriers count != 13!"
    seen_z = set()
    for gb in vstar["goldilocks_barriers"]:
        zt = tuple(sorted(gb["Z"]))
        assert zt in EXPECTED_GOLDILOCKS_Z and zt not in seen_z, f"Unexpected Goldilocks Z={zt}"
        seen_z.add(zt)
    assert seen_z == EXPECTED_GOLDILOCKS_Z, "Missing Goldilocks Z set!"
    return True


def validate_fhat_specs(fhat):
    assert fhat["mq_strs"] == EXPECTED_FHAT_MQ, "Fhat mq_strs mismatch!"
    assert fhat["blocks_coupled"] == [EXPECTED_FHAT_BG, EXPECTED_FHAT_BSEC], "Fhat blocks_coupled mismatch!"
    return True


def validate_universal_entry(entry, port_mq_map, run_dual_check=True):
    pid = entry["port_id"]
    assert pid in port_mq_map, f"Invalid port_id {pid}!"
    assert sorted(entry["mq_strs"]) == port_mq_map[pid], f"Port {pid} mq_strs mismatch!"
    bn, bd = entry["bound"]
    dn, dd = entry["dual"]["target_num"], entry["dual"]["target_den"]
    bf = Fraction(bn, bd)
    df = Fraction(dn, dd)
    assert bf == df, f"Port {pid} advertised bound {bf} != dual target {df}!"
    assert df >= Fraction(53, 47), f"Port {pid} bound {df} < 53/47!"
    assert len(entry["dual"]["S"]) == 0, f"Port {pid} has non-zero slack!"
    if run_dual_check:
        assert verify_dual_cert(entry["mq_strs"], entry["blocks"], entry["dual"])
    return df


def run_negative_controls(vstar, fhat, uni_first, cls_data, port_mq_map):
    passed = 0
    # Control 1-6: Tamper with V* coupled dual (bound, sign, weight, slack, eq weight, missing row)
    mq = vstar["mq_strs"]
    blks = vstar["blocks_coupled"]
    asm = assemble_lp_rows(mq, blks)
    for mode in ("bump_num", "neg_w", "drop_w", "bump_u", "neg_s", "bad_scale"):
        d2 = json.loads(json.dumps(vstar["dual_coupled"]))
        if mode == "bump_num":
            d2["target_num"] += 1
        elif mode == "neg_w":
            d2["W"][0][1] = -d2["W"][0][1]
        elif mode == "drop_w":
            d2["W"].pop(0)
        elif mode == "bump_u":
            d2["U"][0][1] += 1
        elif mode == "neg_s":
            d2["S"] = [[0, -1]]
        elif mode == "bad_scale":
            d2["scale"] += 1
        ok = False
        try:
            verify_dual_cert(mq, blks, d2, asm)
        except AssertionError:
            ok = True
        assert ok, f"Negative control V* dual {mode} failed to reject!"
        passed += 1
    # Control 7-12: Tamper with V* coupled primal
    for mode in ("bump_R", "neg_x", "bump_h0", "perturb_x", "bad_denom", "wrong_exp"):
        p2 = json.loads(json.dumps(vstar["primal_coupled"]))
        if mode == "bump_R":
            p2["x_int"][asm[1]] -= 1
        elif mode == "neg_x":
            p2["x_int"][0] = -1
        elif mode == "bump_h0":
            p2["x_int"][asm[2]] += 1
        elif mode == "perturb_x":
            p2["x_int"][5] += 7
        elif mode == "bad_denom":
            p2["denom"] += 1
        elif mode == "wrong_exp":
            p2["exp_num"] += 1
        ok = False
        try:
            verify_primal_cert(mq, blks, p2, asm)
        except AssertionError:
            ok = True
        assert ok, f"Negative control V* primal {mode} failed to reject!"
        passed += 1
    # Control 13-18: Tamper with Fhat coupled dual & primal
    mqf = fhat["mq_strs"]
    blksf = fhat["blocks_coupled"]
    asmf = assemble_lp_rows(mqf, blksf)
    for mode in ("bump_num", "drop_w", "bump_u"):
        d2 = json.loads(json.dumps(fhat["dual_coupled"]))
        if mode == "bump_num": d2["target_num"] += 1
        elif mode == "drop_w": d2["W"].pop(0)
        elif mode == "bump_u": d2["U"][0][1] += 1
        ok = False
        try:
            verify_dual_cert(mqf, blksf, d2, asmf)
        except AssertionError:
            ok = True
        assert ok, f"Negative control Fhat dual {mode} failed to reject!"
        passed += 1
    for mode in ("bump_R", "perturb_x", "neg_x"):
        p2 = json.loads(json.dumps(fhat["primal_coupled"]))
        if mode == "bump_R": p2["x_int"][asmf[1]] -= 1
        elif mode == "perturb_x": p2["x_int"][3] += 5
        elif mode == "neg_x": p2["x_int"][0] = -1
        ok = False
        try:
            verify_primal_cert(mqf, blksf, p2, asmf)
        except AssertionError:
            ok = True
        assert ok, f"Negative control Fhat primal {mode} failed to reject!"
        passed += 1
    # Control 19-24: Tamper with Universal Port #0 dual
    mqu = uni_first["mq_strs"]
    blksu = uni_first["blocks"]
    asmu = assemble_lp_rows(mqu, blksu)
    for mode in ("bump_num", "neg_w", "drop_w", "bump_u", "bad_scale", "neg_s"):
        d2 = json.loads(json.dumps(uni_first["dual"]))
        if mode == "bump_num": d2["target_num"] += 1
        elif mode == "neg_w": d2["W"][0][1] = -d2["W"][0][1]
        elif mode == "drop_w": d2["W"].pop(0)
        elif mode == "bump_u": d2["U"][0][1] += 1
        elif mode == "bad_scale": d2["scale"] += 1
        elif mode == "neg_s": d2["S"] = [[0, -1]]
        ok = False
        try:
            verify_dual_cert(mqu, blksu, d2, asmu)
        except AssertionError:
            ok = True
        assert ok, f"Negative control Uni#0 {mode} failed to reject!"
        passed += 1
    # Control 25-28: Genuine mutated-JSON attacks exercised through production validators!
    u_mut = json.loads(json.dumps(uni_first))
    u_mut["bound"] = [2, 1]
    ok = False
    try:
        validate_universal_entry(u_mut, port_mq_map, run_dual_check=False)
    except AssertionError:
        ok = True
    assert ok, "Negative control 25 (universal bound spoof) failed to reject!"
    passed += 1
    v_mut = json.loads(json.dumps(vstar))
    v_mut["block_2c"] = v_mut["blocks_coupled"][0]
    ok = False
    try:
        validate_vstar_specs_and_goldilocks(v_mut)
    except AssertionError:
        ok = True
    assert ok, "Negative control 26 (V* block_2c substitution) failed to reject!"
    passed += 1
    c_mut = json.loads(json.dumps(cls_data))
    c_mut["matroids"][0]["vertex_map"]["3"]["port_id"] = 0
    ok = False
    try:
        verify_classification(c_mut)
    except AssertionError:
        ok = True
    assert ok, "Negative control 27 (classification pid collision) failed to reject!"
    passed += 1
    v_mut2 = json.loads(json.dumps(vstar))
    v_mut2["goldilocks_barriers"].pop()
    ok = False
    try:
        validate_vstar_specs_and_goldilocks(v_mut2)
    except AssertionError:
        ok = True
    assert ok, "Negative control 28 (missing Goldilocks Z set) failed to reject!"
    passed += 1
    return passed


def main():
    t0 = time.time()
    ast_res = self_ast_audit()
    print(f"[1/5] Self-AST Zero-Float Audit: PASS {ast_res}", flush=True)

    with open(os.path.join(CERT_DIR, "classification_39_142.json"), "r", encoding="utf-8") as fh:
        cls_data = json.load(fh)
    port_mq_map = verify_classification(cls_data)
    print(f"[2/5] Combinatorial Classification (70 -> 16 -> 743 -> 39 matroids -> 312 -> 142 ports): PASS", flush=True)

    # Verify V* (21 exact integer certificates)
    with open(os.path.join(CERT_DIR, "cert_Vstar.json"), "r", encoding="utf-8") as fh:
        vstar = json.load(fh)
    validate_vstar_specs_and_goldilocks(vstar)
    mq_v = vstar["mq_strs"]
    b_unc = [vstar["blocks_coupled"][0]]
    b_cnd = [vstar["blocks_coupled"][1]]
    b_2c  = [vstar["block_2c"]]
    b_cp  = vstar["blocks_coupled"]
    b_rm  = [vstar["blocks_coupled"][0], vstar["block_2c"]]
    def expect_dual(d, n, den):
        assert Fraction(d["target_num"], d["target_den"]) == Fraction(n, den), f"Dual target mismatch: {d['target_num']}/{d['target_den']} != {n}/{den}"
        assert len(d["S"]) == 0, "Non-zero dual slack!"
    def expect_primal(pr, n, den):
        assert Fraction(pr["exp_num"], pr["exp_den"]) == Fraction(n, den), f"Primal target mismatch: {pr['exp_num']}/{pr['exp_den']} != {n}/{den}"

    expect_dual(vstar["dual_coupled"], 53, 47)
    expect_primal(vstar["primal_coupled"], 53, 47)
    expect_dual(vstar["dual_solo_uncond"], 9, 8)
    expect_primal(vstar["primal_solo_uncond"], 9, 8)
    expect_dual(vstar["dual_solo_2c"], 9, 8)
    expect_primal(vstar["primal_solo_2c"], 9, 8)
    expect_primal(vstar["primal_rm_saturated"], 9, 8)
    expect_primal(vstar["primal_solo_cond_catalytic"], 1, 1)
    assert verify_dual_cert(mq_v, b_cp, vstar["dual_coupled"])
    assert verify_primal_cert(mq_v, b_cp, vstar["primal_coupled"])
    assert verify_dual_cert(mq_v, b_unc, vstar["dual_solo_uncond"])
    assert verify_primal_cert(mq_v, b_unc, vstar["primal_solo_uncond"])
    assert verify_dual_cert(mq_v, b_2c, vstar["dual_solo_2c"])
    assert verify_primal_cert(mq_v, b_2c, vstar["primal_solo_2c"])
    assert verify_primal_cert(mq_v, b_rm, vstar["primal_rm_saturated"])
    assert verify_primal_cert(mq_v, b_cnd, vstar["primal_solo_cond_catalytic"])
    expected_goldilocks = {
        (1, 2), (1, 4), (2, 4), (1,), (2,), (4,),
        (0, 1, 2, 4), (1, 2, 3, 4), (1, 2, 4, 5),
        (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (1, 2, 3, 4, 5),
        (0, 1, 2, 3, 4, 5),
    }
    seen_goldilocks = set()
    assert len(vstar["goldilocks_barriers"]) == 13
    for gb in vstar["goldilocks_barriers"]:
        zt = tuple(sorted(gb["Z"]))
        assert zt in expected_goldilocks and zt not in seen_goldilocks, f"Unexpected Goldilocks Z={zt}"
        seen_goldilocks.add(zt)
        expect_primal(gb["primal"], 9, 8)
        bz = {"steps": [[[1 << 6, 1 << 7], gb["Z"]]], "extra_perms": None}
        assert verify_primal_cert(mq_v, [vstar["blocks_coupled"][0], bz], gb["primal"])
    assert seen_goldilocks == expected_goldilocks
    print(f"[3/5] Dual Vamos V* Strong Duality (53/47) + Catalytic (1) + RM (9/8) + 13 Goldilocks Barriers (21/21 certs): PASS", flush=True)

    # Verify Fhat (6 exact integer certificates + Ingleton equalization + beats BF 2025 38/33)
    with open(os.path.join(CERT_DIR, "cert_Fhat.json"), "r", encoding="utf-8") as fh:
        fhat = json.load(fh)
    validate_fhat_specs(fhat)
    mq_f = fhat["mq_strs"]
    bf_cp = fhat["blocks_coupled"]
    bf_g  = [bf_cp[0]]
    bf_s  = [bf_cp[1]]
    expect_dual(fhat["dual_coupled"], 144, 125)
    expect_primal(fhat["primal_coupled"], 144, 125)
    assert Fraction(144, 125) > Fraction(38, 33) > Fraction(23, 20)
    expect_dual(fhat["dual_solo_BG"], 23, 20)
    expect_primal(fhat["primal_solo_BG"], 23, 20)
    expect_dual(fhat["dual_solo_Bsec"], 8, 7)
    expect_primal(fhat["primal_solo_Bsec"], 8, 7)
    asm_fc = assemble_lp_rows(mq_f, bf_cp)
    assert verify_dual_cert(mq_f, bf_cp, fhat["dual_coupled"], asm_fc)
    assert verify_primal_cert(mq_f, bf_cp, fhat["primal_coupled"], asm_fc)
    assert verify_dual_cert(mq_f, bf_g, fhat["dual_solo_BG"])
    assert verify_primal_cert(mq_f, bf_g, fhat["primal_solo_BG"])
    assert verify_dual_cert(mq_f, bf_s, fhat["dual_solo_Bsec"])
    assert verify_primal_cert(mq_f, bf_s, fhat["primal_solo_Bsec"])
    bo_f = asm_fc[0]
    L_f = fhat["primal_coupled"]["denom"]
    xi_f = fhat["primal_coupled"]["x_int"]
    def Hq(m): return Fraction(xi_f[bo_f[m]], L_f)
    def Ing(a, b, c, d):
        return (-(Hq(a) + Hq(b) - Hq(a | b))
                + (Hq(a | c) + Hq(b | c) - Hq(c) - Hq(a | b | c))
                + (Hq(a | d) + Hq(b | d) - Hq(d) - Hq(a | b | d))
                + (Hq(c) + Hq(d) - Hq(c | d)))
    i1 = Ing((1 << 0) | (1 << 4), (1 << 3) | (1 << 7), (1 << 1) | (1 << 5), (1 << 2) | (1 << 6))
    i2 = Ing((1 << 1) | (1 << 4), (1 << 2) | (1 << 7), (1 << 0) | (1 << 5), (1 << 3) | (1 << 6))
    assert i1 == Fraction(-68, 125) and i2 == Fraction(-68, 125)
    print(f"[4/5] Fhat Strong Duality (144/125, BG=23/20, Bsec=8/7) + Ingleton Equalization (-68/125) (6/6 certs): PASS", flush=True)

    # Verify ALL 142/142 universal integer Farkas dual certificates!
    uni_path = os.path.join(CERT_DIR, "universal_142_duals.json")
    assert os.path.exists(uni_path), "universal_142_duals.json not found yet!"
    with open(uni_path, "r", encoding="utf-8") as fh:
        uni = json.load(fh)
    assert len(uni) == 142
    seen_pids = set()
    min_bound = None
    max_slack = 0
    for entry in uni:
        pid = entry["port_id"]
        seen_pids.add(pid)
        df = validate_universal_entry(entry, port_mq_map, run_dual_check=True)
        if min_bound is None or df < min_bound:
            min_bound = df
    assert seen_pids == set(range(142))
    print(f"[5/5] Universal 142/142 Ports Certified (min={min_bound}, max |S|={max_slack}): PASS", flush=True)

    n_neg = run_negative_controls(vstar, fhat, uni[0], cls_data, port_mq_map)
    print(f"[NEG] Adversarial Negative Controls: {n_neg}/{n_neg} REJECTED AS EXPECTED", flush=True)
    print(f"\nALL 169 EXACT INTEGER CERTIFICATES + CLASSIFICATION + {n_neg} NEGATIVE CONTROLS VERIFIED IN {int(time.time() - t0)}s (ZERO FLOATS)!", flush=True)


if __name__ == "__main__":
    main()