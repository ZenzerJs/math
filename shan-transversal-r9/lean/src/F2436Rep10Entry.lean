import F2436Rep10Block62
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep10_index :
    repsW6[10]? = some [1536, 6144, 9216] := by decide +kernel
theorem w2436_rep10_state :
    canonStateU3W6 24 [1536, 6144, 9216] = f2436_state_r10 := by decide +kernel
theorem w2436_rep10_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 6144, 9216]) = false := by
  rw [w2436_rep10_state]
  exact f2436_done_r10
#print axioms w2436_rep10_index
#print axioms w2436_rep10_state
#print axioms w2436_rep10_closed
end ShanDenseSearch
