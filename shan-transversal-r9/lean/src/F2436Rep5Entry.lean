import F2436Rep5Block90
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep5_index :
    repsW6[5]? = some [1536, 4608, 6144] := by decide +kernel
theorem w2436_rep5_state :
    canonStateU3W6 24 [1536, 4608, 6144] = f2436_state_r5 := by decide +kernel
theorem w2436_rep5_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 4608, 6144]) = false := by
  rw [w2436_rep5_state]
  exact f2436_done_r5
#print axioms w2436_rep5_index
#print axioms w2436_rep5_state
#print axioms w2436_rep5_closed
end ShanDenseSearch
