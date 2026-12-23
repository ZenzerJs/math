import F2436Rep9Block81
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep9_index :
    repsW6[9]? = some [1536, 6144, 8704] := by decide +kernel
theorem w2436_rep9_state :
    canonStateU3W6 24 [1536, 6144, 8704] = f2436_state_r9 := by decide +kernel
theorem w2436_rep9_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 6144, 8704]) = false := by
  rw [w2436_rep9_state]
  exact f2436_done_r9
#print axioms w2436_rep9_index
#print axioms w2436_rep9_state
#print axioms w2436_rep9_closed
end ShanDenseSearch
