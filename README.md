# Catalytic Copy-Lemma Coupling, Goldilocks Conditioning-Set Pruning, and a Universal 53/47 Secret-Sharing Lower Bound for Non-Ingleton Sparse Paving Matroids

Companion verification repository for **Lluis Eriksson**, *"Catalytic Copy-Lemma Coupling, Goldilocks Conditioning-Set Pruning, and a Universal 53/47 Secret-Sharing Lower Bound for Non-Ingleton Sparse Paving Matroids"* (2026).

## Main Results

1. **Universal Improvement of BBFP (*DCC* 2021, Theorem 5.1):** Every non-Ingleton-compliant sparse paving matroid $M = (Q, r)$ (arbitrary $|Q| \ge 8$, rank $r \ge 4$) has at least eight ports satisfying
   $$\sigma(\Gamma) \ge \frac{53}{47} \approx 1.12765957 > \frac{9}{8} = 1.125 \qquad (\Delta = +1/376).$$
   Certified via Lean 4.36.0 kernel verification of the exhaustive covering chain $70 \to 16 \to 743 \twoheadrightarrow 39$ minimal non-Ingleton 8-point sparse paving matroids and consistent canonical-port surjection $312 \twoheadrightarrow 142$ into `canonPorts142` (with exact $S_8$-non-isomorphism and $\mathrm{Aut}(M)$-orbit minimality verified in Layers 1–2), together with **142/142 exact zero-slack integer Farkas duals** (`|S|=0`: 61 at `53/47` via pruned catalytic coupling, 1 at `59/52`, 1 at `33/29`, 1 at `57/50`, 56 at `561/491`, 21 at `8/7`, 1 at `52/45`).
2. **Resolution of Gurpinar (`arXiv:2310.09232v2`, Sec. 6) Explicit Failure on Dual Vamos $V^* \cong V_0^* \cong V_1$:**
   - Certified world record $\sigma(V^*) \ge 53/47$ via coupling $B_{\mathrm{uncond}} = \mathrm{copy}(2,3,6,7 \mid 0,1,4,5)$ (12v, solo `9/8`) with the **purely catalytic** pruned block $B_{\mathrm{cond}} = \mathrm{copy}(6,7 \mid 1,2,4)$ (10v, **solo optimum = `1`**, trivial Shannon bound).
   - **Goldilocks Conditioning-Set Pruning Theorem:** All 13 nonempty comparable conditioning sets around $Z^* = \{1,2,4\}$ inside $\{0,\dots,5\}$ (6 nonempty proper subsets + 7 proper supersets; plus RM-Duality) collapse identically back to `9/8` (`21/21` exact integer strong-duality certificates in `certificates/cert_Vstar.json`).
3. **New Certified World Record on $\hat{F}$ via Cross-Violation Coupling & Exact Ingleton Equalization:**
   - $\sigma(\hat{F}) \ge 144/125 = 1.152000$, strictly beating both Bamiloshin–Farras (*J. Algebraic Combinatorics* 62, 50, 2025, Table 3) standing record `38/33 ≈ 1.15152` (`+2/4125`) and Gurpinar (ISIT 2022 Thm. 2; *Kybernetika* 2024 Thm. 4.2 & Table 2) `23/20 = 1.15` (`+1/500`) (`6/6` exact integer strong-duality certificates in `certificates/cert_Fhat.json`).
   - At our archived exact rational coupled primal optimum ($L = 124{,}500$), both distinct Ingleton violations equalize identically to $-68/125$.

## Three-Layer Independent Verification

### Layer 1 — Pure-Stdlib Zero-Float Python Verifier (`AST=(0,0,0,0)`)
```bash
python3 verify_universal_zero_float.py
```
Verifies all **169 exact integer certificates** against hardcoded expected rational targets (21 $V^*$ incl. all 13 Goldilocks $Z$ sets, 6 $\hat{F}$ incl. `144/125 > 38/33`, 142 universal canonical port duals with `bound == dual target`), the exhaustive `70 -> 16 -> 743 -> 39 -> 312 -> 142` classification (including exact $S_8$-non-isomorphism, $\mathrm{Aut}(M)$-orbit minimality, and `pid -> (mid, rep)` uniqueness), exact Ingleton equalization `-68/125`, and rejects **28/28** planted adversarial mutations.

### Layer 2 — Code-Independent `pytest` + `SymPy` Suite
```bash
pytest -W error -v test_universal_matroid_ss.py
```
Independently reconstructs all base and block symmetry groups (with explicit pairwise subgroup-closure checks), checks $S_8$-non-isomorphism and orbit minimality, and verifies all 169 certificates against hardcoded targets in `sympy.Rational` (0 warnings).

### Layer 3 — Standalone Pure-`Init` Lean 4.36.0 Kernel Proofs
```bash
cd lean
export LEAN_PATH="$PWD"
lean -DwarningAsError=true -o MatroidSSCore.olean MatroidSSCore.lean
lean -DwarningAsError=true -o CertVstar.olean CertVstar.lean
lean -DwarningAsError=true -o CertFhat.olean CertFhat.lean
lean -DwarningAsError=true -o Classification39.olean Classification39.lean
lean -DwarningAsError=true -o UniversalMatroidSS.olean UniversalMatroidSS.lean
lean -DwarningAsError=true AuditAxioms.lean
```
Zero Mathlib, zero `sorry`, zero `native_decide`; all **29/29** exported theorems audit cleanly with strictly standard Lean core axioms (and `[propext]` / empty for all classification, group-validity, and rational cross-product theorems).

## License

Code and certificates: MIT License (`LICENSE`). Manuscript: CC-BY-4.0.