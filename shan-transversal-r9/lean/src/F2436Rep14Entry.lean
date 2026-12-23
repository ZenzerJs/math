import F2436Rep14Block55
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep14_index :
    repsW6[14]? = some [2560, 6144, 9216] := by decide +kernel
theorem w2436_rep14_state :
    canonStateU3W6 24 [2560, 6144, 9216] = f2436_state_r14 := by decide +kernel
theorem w2436_rep14_closed :
    cutEval 4 (canonStateU3W6 24 [2560, 6144, 9216]) = false := by
  rw [w2436_rep14_state]
  exact f2436_done_r14
#print axioms w2436_rep14_index
#print axioms w2436_rep14_state
#print axioms w2436_rep14_closed
end ShanDenseSearch
