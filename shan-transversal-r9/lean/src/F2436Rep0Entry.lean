import F2436Rep0Block82
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep0_index :
    repsW6[0]? = some [1536, 2560, 4608] := by decide +kernel
theorem w2436_rep0_state :
    canonStateU3W6 24 [1536, 2560, 4608] = f2436_state_r0 := by decide +kernel
theorem w2436_rep0_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 2560, 4608]) = false := by
  rw [w2436_rep0_state]
  exact f2436_done_r0
#print axioms w2436_rep0_index
#print axioms w2436_rep0_state
#print axioms w2436_rep0_closed
end ShanDenseSearch
