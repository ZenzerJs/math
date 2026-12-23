import F2436Rep13Block57
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep13_index :
    repsW6[13]? = some [1536, 8704, 10240] := by decide +kernel
theorem w2436_rep13_state :
    canonStateU3W6 24 [1536, 8704, 10240] = f2436_state_r13 := by decide +kernel
theorem w2436_rep13_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 8704, 10240]) = false := by
  rw [w2436_rep13_state]
  exact f2436_done_r13
#print axioms w2436_rep13_index
#print axioms w2436_rep13_state
#print axioms w2436_rep13_closed
end ShanDenseSearch
