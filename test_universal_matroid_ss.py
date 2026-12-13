#!/usr/bin/env python3
"""
Layer-2 Code-Independent Pytest + SymPy Verification Suite for Universal Matroid Secret Sharing.
Re-checks all 169 exact integer certificates (21 V*, 6 Fhat, 142 Universal) and the
743 -> 39 -> 142 combinatorial classification using SymPy Rational arithmetic independently
of verify_universal_zero_float.py.
"""
import itertools, json, os
import pytest
import sympy as sp

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certificates")


def perm_mask(m, p):
    out = 0
    for i, pi in enumerate(p):
        if (m >> i) & 1:
            out |= 1 << pi
    return out


def rebuild_sympy_lp(mq_strs, block_specs):
    mq_sets = {frozenset(int(c) for c in s) for s in mq_strs}
    g8 = []
    for p in itertools.permutations(range(1, 8)):
        full = (0,) + p
        if all(frozenset(full[x] for x in q) in mq_sets for q in mq_sets):
            g8.append(full)
    g8.sort()
    g8_set = set(g8)
    for a in g8:
        for b in g8:
            assert tuple(a[b[i]] for i in range(8)) in g8_set, "g8 failed closure!"
    mq_masks = [sum(1 << int(c) for c in s) for s in mq_strs]

    base_orb = [-1] * 256
    n_bo = 0
    for m in range(1, 256):
        if base_orb[m] != -1:
            continue
        for g in g8:
            base_orb[perm_mask(m, g)] = n_bo
        n_bo += 1

    blocks = []
    for b in block_specs:
        steps = b["steps"]
        extra_perms = b.get("extra_perms")
        n_vars = 8 + sum(len(s[0]) for s in steps)
        gens = []
        for g in g8:
            ext = list(g)
            ok = True
            cur = 8
            for src_blocks, cond_vars in steps:
                if set(ext[v] for v in cond_vars) != set(cond_vars):
                    ok = False
                    break
                imgs = [perm_mask(sb, ext) for sb in src_blocks]
                if not all(im in src_blocks for im in imgs):
                    ok = False
                    break
                for im in imgs:
                    ext.append(cur + src_blocks.index(im))
                cur += len(src_blocks)
            if ok:
                gens.append(tuple(ext))
        if extra_perms:
            for ep in extra_perms:
                assert len(steps) == 2 and steps[0] == steps[1]
                nb = len(steps[0][0])
                assert list(ep) == list(range(8)) + list(range(8 + nb, 8 + 2 * nb)) + list(range(8, 8 + nb))
                gens.append(tuple(ep))
        grp = {tuple(range(n_vars))}
        q = [tuple(range(n_vars))]
        while q:
            g = q.pop()
            for p in gens:
                ng = tuple(p[g[i]] for i in range(n_vars))
                if ng not in grp:
                    grp.add(ng)
                    q.append(ng)
        for a in grp:
            for b in grp:
                assert tuple(a[b[i]] for i in range(n_vars)) in grp, "Block group failed closure!"
        grp = sorted(grp)
        N = 1 << n_vars
        orb = [-1] * N
        n_orb = 0
        for m in range(1, N):
            if orb[m] != -1:
                continue
            for g in grp:
                orb[perm_mask(m, g)] = n_orb
            n_orb += 1

        def mk(terms):
            d = {}
            for mask, coeff in terms:
                if mask:
                    o = orb[mask]
                    d[o] = d.get(o, 0) + coeff
            return tuple(sorted((k, v) for k, v in d.items() if v != 0))

        ub_rows, ub_seen = [], set()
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
                    it = mk([(A, 1), (A | bij, 1), (A | bi, -1), (A | bj, -1)])
                    if it and it not in ub_seen:
                        ub_seen.add(it)
                        ub_rows.append(it)
                    if A == 0:
                        break
                    A = (A - 1) & rem
        eq_rows, eq_seen = [], set()
        cur = 8
        for src_blocks, cond_vars in steps:
            nb = len(src_blocks)
            nvs = list(range(cur, cur + nb))
            nc = len(cond_vars)
            for sc in range(1 << nc):
                bm = sum((1 << cond_vars[k]) for k in range(nc) if (sc >> k) & 1)
                for s1 in range(1, 1 << nb):
                    m1, m2 = bm, bm
                    for k in range(nb):
                        if (s1 >> k) & 1:
                            m1 |= 1 << nvs[k]
                            m2 |= src_blocks[k]
                    it = mk([(m1, 1), (m2, -1)])
                    if it and it not in eq_seen:
                        eq_seen.add(it)
                        eq_rows.append(it)
            prev_all = (1 << cur) - 1
            new_all = sum(1 << v for v in nvs)
            cond_all = sum(1 << v for v in cond_vars)
            ci = mk([(prev_all | new_all, 1), (cond_all, 1), (prev_all, -1), (new_all | cond_all, -1)])
            if ci and ci not in eq_seen:
                eq_seen.add(ci)
                eq_rows.append(ci)
            cur += nb
        coups, cseen = [], set()
        for m in range(1, 256):
            pair = (orb[m], base_orb[m])
            if pair not in cseen:
                cseen.add(pair)
                coups.append(pair)
        blocks.append((n_orb, ub_rows, eq_rows, coups))

    R_col = n_bo
    cur = n_bo + 1
    offs = []
    for blk in blocks:
        offs.append(cur)
        cur += blk[0]
    n_cols = cur
    ub_all, sb_seen = [], set()
    for k in range(1, 8):
        ok = base_orb[1 << k]
        if ok not in sb_seen:
            sb_seen.add(ok)
            ub_all.append(((ok, 1), (R_col, -1)))
    o0 = base_orb[1]
    eq_all, eq_rhs, eq_seen = [((o0, 1),)], [1], set()
    for m7 in range(1, 128):
        mv = m7 << 1
        ov, ov0 = base_orb[mv], base_orb[mv | 1]
        is_q = any((mv & qm) == qm for qm in mq_masks)
        d = {ov0: 1, ov: -1} if ov0 != ov else {}
        if not is_q:
            d[o0] = d.get(o0, 0) - 1
        it = tuple(sorted((k, v) for k, v in d.items() if v != 0))
        if it and it not in eq_seen:
            eq_seen.add(it)
            eq_all.append(it)
            eq_rhs.append(0)
    for blk, off in zip(blocks, offs):
        _, ubs, eqs, coups = blk
        for it in ubs:
            ub_all.append(tuple((off + c, v) for c, v in it))
        for it in eqs:
            eq_all.append(tuple((off + c, v) for c, v in it))
            eq_rhs.append(0)
        for lo, bo in coups:
            eq_all.append(((off + lo, 1), (bo, -1)))
            eq_rhs.append(0)
    return base_orb, R_col, o0, n_cols, ub_all, eq_all, eq_rhs


def check_dual_sympy(asm, dual):
    _, R_col, o0, n_cols, ub_all, eq_all, _ = asm
    assert dual["n_cols"] == n_cols
    scale = sp.Integer(dual["scale"])
    rhs_int = sp.Integer(dual["rhs_int"])
    assert sp.Rational(rhs_int, scale) == sp.Rational(dual["target_num"], dual["target_den"])
    acc = [sp.Integer(0)] * n_cols
    acc[R_col] += scale
    acc[o0] -= rhs_int
    for ri, wv, _ in dual["W"]:
        assert wv > 0
        for col, val in ub_all[ri]:
            acc[col] += sp.Integer(wv) * sp.Integer(val)
    for rj, uv, _ in dual["U"]:
        assert rj >= 1
        for col, val in eq_all[rj]:
            acc[col] -= sp.Integer(uv) * sp.Integer(val)
    for col, sv in dual["S"]:
        assert sv > 0
        acc[col] -= sp.Integer(sv)
    assert all(v == 0 for v in acc)


def check_primal_sympy(asm, primal):
    _, R_col, o0, n_cols, ub_all, eq_all, eq_rhs = asm
    L = sp.Integer(primal["denom"])
    x = [sp.Integer(v) for v in primal["x_int"]]
    assert len(x) == n_cols and all(v >= 0 for v in x)
    assert x[o0] == L
    assert sp.Rational(x[R_col], L) == sp.Rational(primal["exp_num"], primal["exp_den"])
    for it, rhs in zip(eq_all, eq_rhs):
        assert sum(x[c] * sp.Integer(v) for c, v in it) == sp.Integer(rhs) * L
    for it in ub_all:
        assert sum(x[c] * sp.Integer(v) for c, v in it) <= 0


def test_classification_39_and_142():
    with open(os.path.join(CERT_DIR, "classification_39_142.json")) as fh:
        cls = json.load(fh)
    assert cls["n_labeled_v5_extensions"] == 743
    assert cls["n_matroid_classes"] == 39
    assert cls["n_canonical_ports"] == 142
    canon = [set(m["ch_masks"]) for m in cls["matroids"]]
    for e in cls["labeled_to_class"]:
        mapped = {perm_mask(m, e["perm_to_canon"]) for m in e["ch_masks"]}
        assert mapped == canon[e["class_id"]]
    all_s8 = list(itertools.permutations(range(8)))
    sigs = {min(tuple(sorted(perm_mask(x, p) for x in m["ch_masks"])) for p in all_s8) for m in cls["matroids"]}
    assert len(sigs) == 39
    pid_to_canon = {}
    total_orbs = 0
    for m in cls["matroids"]:
        mid = m["matroid_id"]
        cs = set(m["ch_masks"])
        aut_m = [p for p in all_s8 if {perm_mask(x, p) for x in cs} == cs]
        exact_orbs = {min(p[v] for p in aut_m) for v in range(8)}
        total_orbs += len(exact_orbs)
        mat_pids = set()
        for v in range(8):
            vm = m["vertex_map"][str(v)]
            g = vm["aut_to_rep"]
            pid = vm["port_id"]; rep = vm["dealer_rep"]
            assert g[v] == rep
            assert {perm_mask(x, g) for x in cs} == cs
            if pid in pid_to_canon:
                assert pid_to_canon[pid] == (mid, rep)
            else:
                pid_to_canon[pid] = (mid, rep)
            mat_pids.add(pid)
        assert len(mat_pids) == len(exact_orbs)
    assert total_orbs == 142
    assert set(pid_to_canon.keys()) == set(range(142)) and len(set(pid_to_canon.values())) == 142


def test_vstar_strong_duality_and_goldilocks():
    with open(os.path.join(CERT_DIR, "cert_Vstar.json")) as fh:
        v = json.load(fh)
    mq = v["mq_strs"]
    assert sp.Rational(v["dual_coupled"]["target_num"], v["dual_coupled"]["target_den"]) == sp.Rational(53, 47)
    assert sp.Rational(v["primal_coupled"]["exp_num"], v["primal_coupled"]["exp_den"]) == sp.Rational(53, 47)
    assert sp.Rational(v["dual_solo_uncond"]["target_num"], v["dual_solo_uncond"]["target_den"]) == sp.Rational(9, 8)
    assert sp.Rational(v["primal_solo_uncond"]["exp_num"], v["primal_solo_uncond"]["exp_den"]) == sp.Rational(9, 8)
    assert sp.Rational(v["dual_solo_2c"]["target_num"], v["dual_solo_2c"]["target_den"]) == sp.Rational(9, 8)
    assert sp.Rational(v["primal_solo_2c"]["exp_num"], v["primal_solo_2c"]["exp_den"]) == sp.Rational(9, 8)
    assert sp.Rational(v["primal_rm_saturated"]["exp_num"], v["primal_rm_saturated"]["exp_den"]) == sp.Rational(9, 8)
    assert sp.Rational(v["primal_solo_cond_catalytic"]["exp_num"], v["primal_solo_cond_catalytic"]["exp_den"]) == sp.Rational(1, 1)
    asm_cp = rebuild_sympy_lp(mq, v["blocks_coupled"])
    check_dual_sympy(asm_cp, v["dual_coupled"])
    check_primal_sympy(asm_cp, v["primal_coupled"])
    assert sp.Rational(53, 47) > sp.Rational(9, 8)
    asm_u = rebuild_sympy_lp(mq, [v["blocks_coupled"][0]])
    check_dual_sympy(asm_u, v["dual_solo_uncond"])
    check_primal_sympy(asm_u, v["primal_solo_uncond"])
    asm_2c = rebuild_sympy_lp(mq, [v["block_2c"]])
    check_dual_sympy(asm_2c, v["dual_solo_2c"])
    check_primal_sympy(asm_2c, v["primal_solo_2c"])
    asm_rm = rebuild_sympy_lp(mq, [v["blocks_coupled"][0], v["block_2c"]])
    check_primal_sympy(asm_rm, v["primal_rm_saturated"])
    asm_c = rebuild_sympy_lp(mq, [v["blocks_coupled"][1]])
    check_primal_sympy(asm_c, v["primal_solo_cond_catalytic"])
    expected_z = {
        (1, 2), (1, 4), (2, 4), (1,), (2,), (4,),
        (0, 1, 2, 4), (1, 2, 3, 4), (1, 2, 4, 5),
        (0, 1, 2, 3, 4), (0, 1, 2, 4, 5), (1, 2, 3, 4, 5),
        (0, 1, 2, 3, 4, 5),
    }
    seen_z = set()
    assert len(v["goldilocks_barriers"]) == 13
    for gb in v["goldilocks_barriers"]:
        zt = tuple(sorted(gb["Z"]))
        assert zt in expected_z and zt not in seen_z
        seen_z.add(zt)
        assert sp.Rational(gb["primal"]["exp_num"], gb["primal"]["exp_den"]) == sp.Rational(9, 8)
        bz = {"steps": [[[1 << 6, 1 << 7], gb["Z"]]], "extra_perms": None}
        asm_z = rebuild_sympy_lp(mq, [v["blocks_coupled"][0], bz])
        check_primal_sympy(asm_z, gb["primal"])
    assert seen_z == expected_z


def test_fhat_strong_duality_and_equalization():
    with open(os.path.join(CERT_DIR, "cert_Fhat.json")) as fh:
        f = json.load(fh)
    mq = f["mq_strs"]
    assert sp.Rational(f["dual_coupled"]["target_num"], f["dual_coupled"]["target_den"]) == sp.Rational(144, 125)
    assert sp.Rational(f["primal_coupled"]["exp_num"], f["primal_coupled"]["exp_den"]) == sp.Rational(144, 125)
    assert sp.Rational(f["dual_solo_BG"]["target_num"], f["dual_solo_BG"]["target_den"]) == sp.Rational(23, 20)
    assert sp.Rational(f["primal_solo_BG"]["exp_num"], f["primal_solo_BG"]["exp_den"]) == sp.Rational(23, 20)
    assert sp.Rational(f["dual_solo_Bsec"]["target_num"], f["dual_solo_Bsec"]["target_den"]) == sp.Rational(8, 7)
    assert sp.Rational(f["primal_solo_Bsec"]["exp_num"], f["primal_solo_Bsec"]["exp_den"]) == sp.Rational(8, 7)
    asm_cp = rebuild_sympy_lp(mq, f["blocks_coupled"])
    check_dual_sympy(asm_cp, f["dual_coupled"])
    check_primal_sympy(asm_cp, f["primal_coupled"])
    assert sp.Rational(144, 125) > sp.Rational(38, 33) > sp.Rational(23, 20)
    asm_g = rebuild_sympy_lp(mq, [f["blocks_coupled"][0]])
    check_dual_sympy(asm_g, f["dual_solo_BG"])
    check_primal_sympy(asm_g, f["primal_solo_BG"])
    asm_s = rebuild_sympy_lp(mq, [f["blocks_coupled"][1]])
    check_dual_sympy(asm_s, f["dual_solo_Bsec"])
    check_primal_sympy(asm_s, f["primal_solo_Bsec"])
    bo = asm_cp[0]
    L = sp.Integer(f["primal_coupled"]["denom"])
    xi = f["primal_coupled"]["x_int"]
    H = lambda m: sp.Rational(xi[bo[m]], L)
    Ing = lambda a, b, c, d: -(H(a)+H(b)-H(a|b)) + (H(a|c)+H(b|c)-H(c)-H(a|b|c)) + (H(a|d)+H(b|d)-H(d)-H(a|b|d)) + (H(c)+H(d)-H(c|d))
    assert Ing((1<<0)|(1<<4), (1<<3)|(1<<7), (1<<1)|(1<<5), (1<<2)|(1<<6)) == sp.Rational(-68, 125)
    assert Ing((1<<1)|(1<<4), (1<<2)|(1<<7), (1<<0)|(1<<5), (1<<3)|(1<<6)) == sp.Rational(-68, 125)


def test_universal_142_all_ge_53_47():
    with open(os.path.join(CERT_DIR, "universal_142_duals.json")) as fh:
        uni = json.load(fh)
    assert len(uni) == 142
    for entry in uni:
        bn, bd = entry["bound"]
        dn, dd = entry["dual"]["target_num"], entry["dual"]["target_den"]
        assert sp.Rational(bn, bd) == sp.Rational(dn, dd)
        assert sp.Rational(dn, dd) >= sp.Rational(53, 47)
        assert len(entry["dual"]["S"]) == 0
        asm = rebuild_sympy_lp(entry["mq_strs"], entry["blocks"])
        check_dual_sympy(asm, entry["dual"])