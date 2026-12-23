import F2436Rep6Block63
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep6_index :
    repsW6[6]? = some [1536, 4608, 8448] := by decide +kernel
theorem w2436_rep6_state :
    canonStateU3W6 24 [1536, 4608, 8448] = f2436_state_r6 := by decide +kernel
theorem w2436_rep6_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 4608, 8448]) = false := by
  rw [w2436_rep6_state]
  exact f2436_done_r6
#print axioms w2436_rep6_index
#print axioms w2436_rep6_state
#print axioms w2436_rep6_closed
end ShanDenseSearch
