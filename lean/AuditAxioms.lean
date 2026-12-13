import UniversalMatroidSS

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

-- Fhat (4)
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
