import F2436Rep11Block89
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep11_index :
    repsW6[11]? = some [1536, 6144, 10240] := by decide +kernel
theorem w2436_rep11_state :
    canonStateU3W6 24 [1536, 6144, 10240] = f2436_state_r11 := by decide +kernel
theorem w2436_rep11_closed :
    cutEval 4 (canonStateU3W6 24 [1536, 6144, 10240]) = false := by
  rw [w2436_rep11_state]
  exact f2436_done_r11
#print axioms w2436_rep11_index
#print axioms w2436_rep11_state
#print axioms w2436_rep11_closed
end ShanDenseSearch
