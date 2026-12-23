import F2436Rep7Block122
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep7_index :
    repsW6[7]? = some [1536, 4608, 10240] := by decide +kernel
theorem w2436_rep7_state :
    canonStateU3W6 24 [1536, 4608, 10240] = f2436_state_r7 := by decide +kernel
theorem w2436_rep7_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 4608, 10240]) = false := by
  rw [w2436_rep7_state]
  exact f2436_done_r7
#print axioms w2436_rep7_index
#print axioms w2436_rep7_state
#print axioms w2436_rep7_closed
end ShanDenseSearch
