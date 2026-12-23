import F2436Rep2Block46
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep2_index :
    repsW6[2]? = some [1536, 2560, 8704] := by decide +kernel
theorem w2436_rep2_state :
    canonStateU3W6 24 [1536, 2560, 8704] = f2436_state_r2 := by decide +kernel
theorem w2436_rep2_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 2560, 8704]) = false := by
  rw [w2436_rep2_state]
  exact f2436_done_r2
#print axioms w2436_rep2_index
#print axioms w2436_rep2_state
#print axioms w2436_rep2_closed
end ShanDenseSearch
