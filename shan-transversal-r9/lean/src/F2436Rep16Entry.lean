import F2436Rep16Block47
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep16_index :
    repsW6[16]? = some [6144, 9216, 10240] := by decide +kernel
theorem w2436_rep16_state :
    canonStateU3W6 24 [6144, 9216, 10240] = f2436_state_r16 := by decide +kernel
theorem w2436_rep16_closed :
    cutEval 4 (canonStateU3W6 24 [6144, 9216, 10240]) = false := by
  rw [w2436_rep16_state]
  exact f2436_done_r16
#print axioms w2436_rep16_index
#print axioms w2436_rep16_state
#print axioms w2436_rep16_closed
end ShanDenseSearch
