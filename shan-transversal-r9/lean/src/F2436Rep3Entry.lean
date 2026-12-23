import F2436Rep3Block99
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep3_index :
    repsW6[3]? = some [1536, 2560, 9216] := by decide +kernel
theorem w2436_rep3_state :
    canonStateU3W6 24 [1536, 2560, 9216] = f2436_state_r3 := by decide +kernel
theorem w2436_rep3_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 2560, 9216]) = false := by
  rw [w2436_rep3_state]
  exact f2436_done_r3
#print axioms w2436_rep3_index
#print axioms w2436_rep3_state
#print axioms w2436_rep3_closed
end ShanDenseSearch
