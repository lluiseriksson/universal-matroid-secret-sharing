#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
echo "[1/6] Compiling MatroidSSCore.lean..."
lean -DwarningAsError=true -o MatroidSSCore.olean MatroidSSCore.lean
echo "[2/6] Compiling CertVstar.lean..."
lean -DwarningAsError=true -o CertVstar.olean CertVstar.lean
echo "[3/6] Compiling CertFhat.lean..."
lean -DwarningAsError=true -o CertFhat.olean CertFhat.lean
echo "[4/6] Compiling Classification39.lean..."
lean -DwarningAsError=true -o Classification39.olean Classification39.lean
echo "[5/6] Compiling UniversalMatroidSS.lean..."
lean -DwarningAsError=true -o UniversalMatroidSS.olean UniversalMatroidSS.lean
echo "[6/6] Auditing Axioms (AuditAxioms.lean)..."
lean -DwarningAsError=true AuditAxioms.lean
echo "ALL LEAN 4.36.0 PROOFS & AXIOM AUDIT PASSED!"