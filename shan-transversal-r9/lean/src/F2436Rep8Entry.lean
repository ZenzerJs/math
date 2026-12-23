import F2436Rep8Block146
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep8_index :
    repsW6[8]? = some [1536, 6144, 8448] := by decide +kernel
theorem w2436_rep8_state :
    canonStateU3W6 24 [1536, 6144, 8448] = f2436_state_r8 := by decide +kernel
theorem w2436_rep8_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 6144, 8448]) = false := by
  rw [w2436_rep8_state]
  exact f2436_done_r8
#print axioms w2436_rep8_index
#print axioms w2436_rep8_state
#print axioms w2436_rep8_closed
end ShanDenseSearch
