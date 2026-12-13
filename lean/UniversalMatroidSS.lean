import MatroidSSCore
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
