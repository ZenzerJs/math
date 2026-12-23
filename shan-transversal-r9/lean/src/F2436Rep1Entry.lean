import F2436Rep1Block50
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep1_index :
    repsW6[1]? = some [1536, 2560, 6144] := by decide +kernel
theorem w2436_rep1_state :
    canonStateU3W6 24 [1536, 2560, 6144] = f2436_state_r1 := by decide +kernel
theorem w2436_rep1_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 2560, 6144]) = false := by
  rw [w2436_rep1_state]
  exact f2436_done_r1
#print axioms w2436_rep1_index
#print axioms w2436_rep1_state
#print axioms w2436_rep1_closed
end ShanDenseSearch
