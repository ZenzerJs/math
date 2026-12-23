import F2436Rep4Block61
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep4_index :
    repsW6[4]? = some [1536, 2560, 10240] := by decide +kernel
theorem w2436_rep4_state :
    canonStateU3W6 24 [1536, 2560, 10240] = f2436_state_r4 := by decide +kernel
theorem w2436_rep4_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 2560, 10240]) = false := by
  rw [w2436_rep4_state]
  exact f2436_done_r4
#print axioms w2436_rep4_index
#print axioms w2436_rep4_state
#print axioms w2436_rep4_closed
end ShanDenseSearch
