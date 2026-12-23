import Fano2436Parent
import Fano2436_0_1
import Fano2436_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem w2436_rep15_member : [2560, 8704, 10240] ∈ repsW6 := by decide +kernel

theorem w2436_rep15_frontier :
    canonCutU3W6 24 [2560, 8704, 10240] 1 =
      [w2436_join_parent, w2436_state_0_1, w2436_state_0_2] := by decide +kernel

theorem w2436_rep15_closed : cutEval 4 (canonStateU3W6 24 [2560, 8704, 10240]) = false := by
  rw [← frontier_correct 4 1]
  change (canonCutU3W6 24 [2560, 8704, 10240] 1).any (cutEval 4) = false
  rw [w2436_rep15_frontier]
  simp [w2436_join_parent_closed, w2436_closed_0_1, w2436_closed_0_2]

theorem w2436_rep15_index :
    repsW6[15]? = some [2560, 8704, 10240] := by decide +kernel

#print axioms w2436_rep15_member
#print axioms w2436_rep15_frontier
#print axioms w2436_rep15_closed
#print axioms w2436_rep15_index
end ShanDenseSearch
