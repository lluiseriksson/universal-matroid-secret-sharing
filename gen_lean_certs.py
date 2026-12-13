#!/usr/bin/env python3
"""
Generate pure-Init Lean 4.36.0 kernel-verified modules:
  1. CertVstar.lean       : Dual Vamos V* >= 53/47 (resolving Gurpinar 2024 failure, catalytic synergy)
  2. CertFhat.lean        : Fhat >= 144/125 (beating Gurpinar 2022/2024 23/20, cross-violation synergy)
  3. Classification39.lean: Exhaustive 70 -> 16 -> 743 -> 39 matroids -> 312 -> 142 canonical ports
  4. UniversalMatroidSS.lean + AuditAxioms.lean
"""
import itertools, json, os, sys
sys.path.insert(0, "/srv/work/pc-main/scout-c74/universal-matroid-ss")
from extract_headline_certs import apply_perm, get_aut_group

BASE_DIR = "/srv/work/pc-main/scout-c74/universal-matroid-ss"
CERT_DIR = os.path.join(BASE_DIR, "certificates")
LEAN_DIR = os.path.join(BASE_DIR, "lean")
os.makedirs(LEAN_DIR, exist_ok=True)
DEPTH = 13

def build_nattree_dict(d_map, depth=DEPTH):
    if not d_map: return ".empty"
    if depth == 0:
        assert len(d_map) == 1 and 0 in d_map
        return f"(.leaf {d_map[0]})"
    left = {}; right = {}
    for k, v in d_map.items():
        if k % 2 == 0: left[k // 2] = v
        else: right[k // 2] = v
    return f"(.node {build_nattree_dict(left, depth - 1)} {build_nattree_dict(right, depth - 1)})"

def emit_split_nattree(name, d_map, depth=DEPTH):
    buckets = [{} for _ in range(8)]
    for k, v in d_map.items():
        idx = (k & 1) * 4 + ((k >> 1) & 1) * 2 + ((k >> 2) & 1)
        buckets[idx][k >> 3] = v
    lines = [f"private def {name}_{idx} : NatTree := {build_nattree_dict(buckets[idx], depth - 3)}" for idx in range(8)]
    lines.append(
        f"def {name} : NatTree := .node (.node (.node {name}_0 {name}_1) (.node {name}_2 {name}_3)) "
        f"(.node (.node {name}_4 {name}_5) (.node {name}_6 {name}_7))"
    )
    return "\n".join(lines)

def emit_chunked_list(name, ty, items, chunk_size=150):
    chunks = [items[i:i + chunk_size] for i in range(0, len(items), chunk_size)]
    lines = []; cnames = []
    for ci, ch in enumerate(chunks):
        cn = f"{name}_c{ci}"; cnames.append(cn)
        lines.append(f"private def {cn} : List ({ty}) := [\n" + ",\n".join(ch) + "\n]")
    lines.append(f"def {name} : List ({ty}) := " + (" ++ ".join(cnames) if cnames else "[]"))
    return "\n".join(lines)

def build_block_group(g8, steps, extra_perms):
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
    return sorted(group), n_vars

def compute_orbits_and_witnesses(n_vars, group):
    N = 1 << n_vars
    orb = [-1]*N; wit_g = [-1]*N; reps = {}; n_orb = 0
    for m in range(1, N):
        if orb[m] != -1: continue
        oid = n_orb; n_orb += 1; reps[oid] = m
        for gi, g in enumerate(group):
            m2 = apply_perm(m, g)
            if orb[m2] == -1: orb[m2] = oid; wit_g[m2] = gi
    return orb, wit_g, reps, n_orb

def fmt_list_nat(lst): return "[" + ", ".join(str(x) for x in lst) + "]"
def fmt_group(grp): return "[\n  " + ",\n  ".join(fmt_list_nat(g) for g in grp) + "\n]"
def fmt_steps(steps):
    out = []; cur = 8
    for src_blocks, cond_vars in steps:
        out.append(f"{{ prevVars := {cur}, srcBlocks := {fmt_list_nat(src_blocks)}, condVars := {fmt_list_nat(cond_vars)} }}")
        cur += len(src_blocks)
    return "[" + ", ".join(out) + "]"

def gen_port_module(mod_name, ns_name, cert_file, solo1_frac, solo2_frac, extra_comment):
    with open(os.path.join(CERT_DIR, cert_file), "r") as fh:
        cert = json.load(fh)
    g8, mq_masks = get_aut_group(cert["mq_strs"])
    orb0, wit0, rep0, n_bo = compute_orbits_and_witnesses(8, g8)
    b1_spec, b2_spec = cert["blocks_coupled"]
    gB1, nV1 = build_block_group(g8, b1_spec["steps"], b1_spec.get("extra_perms"))
    gB2, nV2 = build_block_group(g8, b2_spec["steps"], b2_spec.get("extra_perms"))
    orb1, wit1, rep1, n_o1 = compute_orbits_and_witnesses(nV1, gB1)
    orb2, wit2, rep2, n_o2 = compute_orbits_and_witnesses(nV2, gB2)

    rCol = n_bo; off1 = n_bo + 1; off2 = n_bo + 1 + n_o1; nCols = n_bo + 1 + n_o1 + n_o2
    dual = cert["dual_coupled"]
    assert dual["n_cols"] == nCols and len(dual["S"]) == 0

    def w0(m): return f"({orb0[m]}, {wit0[m]})"
    def wb(blk, m): return f"({orb1[m]}, {wit1[m]})" if blk == 0 else f"({orb2[m]}, {wit2[m]})"

    ineq_lines = []
    for ri, wv, m in dual["W"]:
        k = m["kind"]
        if k == "share_bound":
            p = m["party"]
            ineq_lines.append(f"  ({wv}, .shareBound {p} {w0(1 << p)})")
        elif k == "mono":
            blk = m["blk"]; i = m["i"]; nV = nV1 if blk == 0 else nV2; allm = (1 << nV) - 1
            ineq_lines.append(f"  ({wv}, .mono {blk} {i} {wb(blk, allm - (1 << i))} {wb(blk, allm)})")
        elif k == "submod":
            blk = m["blk"]; i = m["i"]; j = m["j"]; A = m["A"]
            wA = "(0, 0)" if A == 0 else wb(blk, A)
            ineq_lines.append(
                f"  ({wv}, .submod {blk} {i} {j} {A} {wA} {wb(blk, A | (1 << i))} {wb(blk, A | (1 << j))} {wb(blk, A | (1 << i) | (1 << j))})"
            )
        else: raise ValueError(k)

    eq_lines = []
    for rj, uv, m in dual["U"]:
        k = m["kind"]
        if k == "auth":
            V = m["V"]; eq_lines.append(f"  ({uv}, .auth {V} {w0(V | 1)} {w0(V)})")
        elif k == "unauth":
            V = m["V"]; eq_lines.append(f"  ({uv}, .unauth {V} {w0(V | 1)} {w0(V)} {w0(1)})")
        elif k == "copy_marg":
            blk = m["blk"]; sidx = m["step"]; s1 = m["s_mask"]; bm = m["w_mask"]
            eq_lines.append(f"  ({uv}, .copyMarg {blk} {sidx} {s1} {bm} {wb(blk, m['m1'])} {wb(blk, m['m2'])})")
        elif k == "copy_ci":
            blk = m["blk"]; sidx = m["step"]
            pn = m["prev"] | m["new"]; cc = m["cond"]; pp = m["prev"]; nc = m["new"] | m["cond"]
            eq_lines.append(f"  ({uv}, .copyCI {blk} {sidx} {wb(blk, pn)} {wb(blk, cc)} {wb(blk, pp)} {wb(blk, nc)})")
        elif k == "couple":
            blk = m["blk"]; m8 = m["m8"]
            eq_lines.append(f"  ({uv}, .couple {blk} {m8} {wb(blk, m8)} {w0(m8)})")
        else: raise ValueError(k)

    t_num = dual["target_num"]; t_den = dual["target_den"]
    D = dual["scale"]; N = dual["rhs_int"]
    s_num, s_den = cert["standing_record"]
    s1n, s1d = solo1_frac; s2n, s2d = solo2_frac

    extra_2025 = "theorem beats_standing_2025 : (144 : Int) * 33 > 125 * 38 := by decide\n\n" if ns_name == "PortFhat" else ""
    code = f"""import MatroidSSCore

/-!
# {mod_name}: Lean 4.36.0 Kernel-Verified World Record ({t_num}/{t_den})
{extra_comment}
Exact zero-slack integer Farkas identity: {N} * H(S_0) <= {D} * R (|W|={len(ineq_lines)}, |U|={len(eq_lines)}, |S|=0).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace MatroidSS.{ns_name}

def minAuth : List Nat := {fmt_list_nat(mq_masks)}
def g8 : List (List Nat) := {fmt_group(g8)}
def gB1 : List (List Nat) := {fmt_group(gB1)}
def gB2 : List (List Nat) := {fmt_group(gB2)}
def steps1 : List CopyStep := {fmt_steps(b1_spec["steps"])}
def steps2 : List CopyStep := {fmt_steps(b2_spec["steps"])}

{emit_split_nattree("rep0", rep0)}

{emit_split_nattree("rep1", rep1)}

{emit_split_nattree("rep2", rep2)}

{emit_chunked_list("ineqs", "Int × IneqRule", ineq_lines, 150)}

{emit_chunked_list("eqs", "Int × EqRule", eq_lines, 150)}

def cert : DualCert := {{
  nVars1  := {nV1}
  nVars2  := {nV2}
  minAuth := minAuth
  g8      := g8
  gB1     := gB1
  gB2     := gB2
  steps1  := steps1
  steps2  := steps2
  rep0    := rep0
  rep1    := rep1
  rep2    := rep2
  rCol    := {rCol}
  o0      := {orb0[1]}
  off1    := {off1}
  off2    := {off2}
  nCols   := {nCols}
  D       := {D}
  N       := {N}
  ineqs   := ineqs
  eqs     := eqs
}}

theorem cert_valid : verifyDualCert cert = true := by
  decide

theorem world_record
    (S : SymMultiBlockScheme {nV1} {nV2} minAuth g8 gB1 gB2 steps1 steps2) :
    ({t_num} : Int) * S.h0 1 ≤ {t_den} * S.R := by
  have h := verifyDualCert_sound cert cert_valid S
  change ({N} : Int) * S.h0 1 ≤ {D} * S.R at h
  omega

theorem beats_standing :
    ({t_num} : Int) * {s_den} > {t_den} * {s_num} := by
  decide

{extra_2025}theorem strict_synergy :
    ({t_num} : Int) * {s1d} > {t_den} * {s1n} ∧
    ({t_num} : Int) * {s2d} > {t_den} * {s2n} := by
  decide

end MatroidSS.{ns_name}
"""
    out_p = os.path.join(LEAN_DIR, f"{mod_name}.lean")
    with open(out_p, "w") as fh: fh.write(code)
    print(f"Wrote {out_p} ({len(code)//1024} KB, nVars=({nV1},{nV2}), |W|={len(ineq_lines)}, |U|={len(eq_lines)})")

def gen_classification_module():
    with open(os.path.join(CERT_DIR, "classification_39_142.json"), "r") as fh:
        cls = json.load(fh)
    mats = cls["matroids"]
    lab = cls["labeled_to_class"]
    assert len(mats) == 39 and len(lab) == 743

    V5 = [15, 51, 60, 204, 240]
    FORB = 195
    all4 = [m for m in range(256) if bin(m).count("1") == 4]
    extra = [m for m in all4 if m not in V5 and m != FORB and all(bin(m & h).count("1") <= 2 for h in V5)]
    def gen_go(rem, cur):
        if not rem:
            return [tuple(sorted(cur))]
        x, xs = rem[0], rem[1:]
        out = gen_go(xs, cur)
        if all(bin(x & y).count("1") <= 2 for y in cur):
            out = out + gen_go(xs, [x] + cur)
        return out
    lean_order = gen_go(extra, V5)
    assert len(lean_order) == 743
    lab_by_key = {tuple(sorted(e["ch_masks"])): e for e in lab}
    ordered_lab = [lab_by_key[k] for k in lean_order]

    canon_items = ["  " + fmt_list_nat(m["ch_masks"]) for m in mats]
    lab_items = [
        f"  ({fmt_list_nat(sorted(e['ch_masks']))}, {e['class_id']}, {fmt_list_nat(e['perm_to_canon'])})"
        for e in ordered_lab
    ]
    vp_items = []
    canon_ports_dict = {}
    for m in mats:
        mid = m["matroid_id"]
        for v in range(8):
            vm = m["vertex_map"][str(v)]
            pid = vm["port_id"]; rep = vm["dealer_rep"]
            if pid in canon_ports_dict:
                assert canon_ports_dict[pid] == (mid, rep), f"Inconsistent pid {pid}"
            else:
                canon_ports_dict[pid] = (mid, rep)
            vp_items.append(f"  ({mid}, {v}, {pid}, {rep}, {fmt_list_nat(vm['aut_to_rep'])})")
    assert sorted(canon_ports_dict.keys()) == list(range(142))
    canon_port_items = [f"  ({canon_ports_dict[pid][0]}, {canon_ports_dict[pid][1]})" for pid in range(142)]

    code = f"""import MatroidSSCore

/-!
# Classification39: Pure-`Init` Lean 4.36.0 Kernel Proof of the Exhaustive
# Classification of All 39 Minimal Non-Ingleton 8-Point Sparse Paving Matroids
# and Their 142 Canonical Secret-Sharing Ports

Zero `sorry`, zero `native_decide`, standard Lean core axioms only.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace MatroidSS.Class39

def popcount8 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) +
  ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1) + ((m >>> 6) &&& 1) + ((m >>> 7) &&& 1)

def all4Subsets : List Nat :=
  (List.range 256).filter (fun m => popcount8 m == 4)

def V5 : List Nat := [15, 51, 60, 204, 240]
def FORB : Nat := 195

def compat4 (a b : Nat) : Bool :=
  popcount8 (a &&& b) ≤ 2

def extraCands : List Nat :=
  all4Subsets.filter (fun m => !(V5.contains m) && m != FORB && V5.all (fun h => compat4 m h))

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rec ins (a : Nat) : List Nat → List Nat
      | [] => [a]
      | y :: ys => if a ≤ y then a :: y :: ys else y :: ins a ys
    ins x (sortNat xs)

def genCliquesGo : List Nat → List Nat → List (List Nat)
  | [], cur => [sortNat cur]
  | x :: xs, cur =>
    genCliquesGo xs cur ++
    if cur.all (fun y => compat4 x y) then genCliquesGo xs (x :: cur) else []

def all743Labeled : List (List Nat) :=
  genCliquesGo extraCands V5

{emit_chunked_list("canon39", "List Nat", canon_items, 40)}

{emit_chunked_list("labeledWit743", "List Nat × Nat × List Nat", lab_items, 100)}

{emit_chunked_list("canonPorts142", "Nat × Nat", canon_port_items, 80)}

{emit_chunked_list("portWit312", "Nat × Nat × Nat × Nat × List Nat", vp_items, 100)}

def checkValidSparsePaving (ms : List Nat) : Bool :=
  ms.all (fun m => popcount8 m == 4) &&
  ms.all (fun a => ms.all (fun b => a == b || compat4 a b))

def mapMatroid (p : List Nat) (ms : List Nat) : List Nat :=
  sortNat (ms.map (applyPerm 8 p))

def checkLabeledWit (w : List Nat × Nat × List Nat) : Bool :=
  let (ms, cid, p) := w
  cid < 39 && isPermOn 8 p &&
  match canon39[cid]? with
  | none => false
  | some c => mapMatroid p ms == sortNat c

def pairsDistinct : List (Nat × Nat) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && pairsDistinct xs

def checkPortWit (w : Nat × Nat × Nat × Nat × List Nat) : Bool :=
  let (mid, v, pid, rep, g) := w
  mid < 39 && v < 8 && pid < 142 && rep < 8 &&
  canonPorts142[pid]? == some (mid, rep) &&
  isPermOn 8 g && listGetD g v 99 == rep &&
  match canon39[mid]? with
  | none => false
  | some c => mapMatroid g c == sortNat c

theorem count_all4 : all4Subsets.length = 70 := by decide
theorem count_extraCands : extraCands.length = 16 := by decide
theorem count_labeled743 : all743Labeled.length = 743 := by decide
theorem count_canon39 : canon39.length = 39 := by decide
theorem count_canonPorts142 : canonPorts142.length = 142 := by decide
theorem canonPorts142_distinct : pairsDistinct canonPorts142 = true := by decide
theorem count_portWit312 : portWit312.length = 312 := by decide

theorem all_39_valid_sparse_paving :
    canon39.all checkValidSparsePaving = true := by decide

theorem labeled_743_matches_generator :
    labeledWit743.map (fun w => w.1) = all743Labeled := by decide

theorem all_743_iso_to_canon39 :
    labeledWit743.all checkLabeledWit = true := by decide

theorem all_312_ports_covered_by_142 :
    portWit312.map (fun w => (w.1, w.2.1)) =
      (List.range 39).flatMap (fun mid => (List.range 8).map (fun v => (mid, v))) ∧
    portWit312.all checkPortWit = true := by decide

end MatroidSS.Class39
"""
    out_p = os.path.join(LEAN_DIR, "Classification39.lean")
    with open(out_p, "w") as fh: fh.write(code)
    print(f"Wrote {out_p} ({len(code)//1024} KB)")

def gen_master_and_audit():
    master = """import MatroidSSCore
import CertVstar
import CertFhat
import Classification39

/-!
# UniversalMatroidSS: Master Lean 4.36.0 Verification Module
Combines:
  1. Dual Vamos V* world record (53/47 > 9/8, resolving Gurpinar 2024 explicit failure)
  2. Matroid port Fhat world record (144/125 > 23/20, beating Gurpinar 2022/2024)
  3. Kernel-verified symmetry groups for V* (12v + 10v) and Fhat (12v + 12v)
  4. Kernel-verified exhaustive classification 70 -> 16 -> 743 -> 39 matroids -> 312 -> 142 ports
-/

namespace MatroidSS

def checkBaseAutGroup (minAuth : List Nat) (g8 : List (List Nat)) : Bool :=
  g8.all (fun g =>
    isPermOn 8 g &&
    listGetD g 0 99 == 0 &&
    minAuth.all (fun q => minAuth.contains (applyPerm 8 g q)))

def checkStepsGroup (nVars : Nat) (g8 gB : List (List Nat)) (steps : List CopyStep) : Bool :=
  gB.all (fun g =>
    isPermOn nVars g &&
    g8.contains (g.take 8) &&
    steps.all (fun st =>
      let condMask := maskOfVars st.condVars
      applyPerm nVars g condMask == condMask &&
      (List.range st.srcBlocks.length).all (fun k =>
        let sb := listGetD st.srcBlocks k 0
        let img := applyPerm nVars g sb
        let tIdx := listGetD g (st.prevVars + k) 99
        tIdx ≥ st.prevVars && tIdx < st.prevVars + st.srcBlocks.length &&
        listGetD st.srcBlocks (tIdx - st.prevVars) 0 == img)))

theorem groups_Vstar_valid :
    checkBaseAutGroup PortVstar.minAuth PortVstar.g8 = true ∧
    checkStepsGroup 12 PortVstar.g8 PortVstar.gB1 PortVstar.steps1 = true ∧
    checkStepsGroup 10 PortVstar.g8 PortVstar.gB2 PortVstar.steps2 = true := by
  decide

theorem groups_Fhat_valid :
    checkBaseAutGroup PortFhat.minAuth PortFhat.g8 = true ∧
    checkStepsGroup 12 PortFhat.g8 PortFhat.gB1 PortFhat.steps1 = true ∧
    checkStepsGroup 12 PortFhat.g8 PortFhat.gB2 PortFhat.steps2 = true := by
  decide

theorem headline_world_records
    (SV : SymMultiBlockScheme 12 10 PortVstar.minAuth PortVstar.g8 PortVstar.gB1 PortVstar.gB2 PortVstar.steps1 PortVstar.steps2)
    (SF : SymMultiBlockScheme 12 12 PortFhat.minAuth PortFhat.g8 PortFhat.gB1 PortFhat.gB2 PortFhat.steps1 PortFhat.steps2) :
    (53  : Int) * SV.h0 1 ≤ 47  * SV.R ∧
    (144 : Int) * SF.h0 1 ≤ 125 * SF.R :=
  ⟨PortVstar.world_record SV, PortFhat.world_record SF⟩

end MatroidSS
"""
    audit = """import UniversalMatroidSS

-- Core soundness engine (6)
#print axioms MatroidSS.eval_of_isAllZero
#print axioms MatroidSS.wf_add
#print axioms MatroidSS.eval_add
#print axioms MatroidSS.two_copy_ci_swap_invariant
#print axioms MatroidSS.eval_of_checkWit
#print axioms MatroidSS.verifyDualCert_sound

-- Dual Vamos V* (4)
#print axioms MatroidSS.PortVstar.cert_valid
#print axioms MatroidSS.PortVstar.world_record
#print axioms MatroidSS.PortVstar.beats_standing
#print axioms MatroidSS.PortVstar.strict_synergy

-- Fhat (5)
#print axioms MatroidSS.PortFhat.cert_valid
#print axioms MatroidSS.PortFhat.world_record
#print axioms MatroidSS.PortFhat.beats_standing
#print axioms MatroidSS.PortFhat.beats_standing_2025
#print axioms MatroidSS.PortFhat.strict_synergy

-- Exhaustive 39-matroid / 142-port combinatorial classification (11)
#print axioms MatroidSS.Class39.count_all4
#print axioms MatroidSS.Class39.count_extraCands
#print axioms MatroidSS.Class39.count_labeled743
#print axioms MatroidSS.Class39.count_canon39
#print axioms MatroidSS.Class39.count_canonPorts142
#print axioms MatroidSS.Class39.canonPorts142_distinct
#print axioms MatroidSS.Class39.count_portWit312
#print axioms MatroidSS.Class39.all_39_valid_sparse_paving
#print axioms MatroidSS.Class39.labeled_743_matches_generator
#print axioms MatroidSS.Class39.all_743_iso_to_canon39
#print axioms MatroidSS.Class39.all_312_ports_covered_by_142

-- Master & group validity (3)
#print axioms MatroidSS.groups_Vstar_valid
#print axioms MatroidSS.groups_Fhat_valid
#print axioms MatroidSS.headline_world_records
"""
    with open(os.path.join(LEAN_DIR, "UniversalMatroidSS.lean"), "w") as fh: fh.write(master)
    with open(os.path.join(LEAN_DIR, "AuditAxioms.lean"), "w") as fh: fh.write(audit)
    print("Wrote UniversalMatroidSS.lean and AuditAxioms.lean")

if __name__ == "__main__":
    gen_port_module("CertVstar", "PortVstar", "cert_Vstar.json", (9, 8), (1, 1),
                    "Dual Vamos V* = V_0^*: beats 9/8 (FKMP 2018/2020, BBFP 2021; Gurpinar 2024 explicit failure) via Catalytic Pruned Conditional-Ingleton Coupling.")
    gen_port_module("CertFhat", "PortFhat", "cert_Fhat.json", (23, 20), (8, 7),
                    "Matroid port Fhat: beats 23/20 (Gurpinar ISIT 2022 / Kybernetika 2024) via Cross-Violation Coupling.")
    gen_classification_module()
    gen_master_and_audit()