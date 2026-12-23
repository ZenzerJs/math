import F2436Rep12Block66
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep12_index :
    repsW6[12]? = some [1536, 8704, 9216] := by decide +kernel
theorem w2436_rep12_state :
    canonStateU3W6 24 [1536, 8704, 9216] = f2436_state_r12 := by decide +kernel
theorem w2436_rep12_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 8704, 9216]) = false := by
  rw [w2436_rep12_state]
  exact f2436_done_r12
#print axioms w2436_rep12_index
#print axioms w2436_rep12_state
#print axioms w2436_rep12_closed
end ShanDenseSearch
