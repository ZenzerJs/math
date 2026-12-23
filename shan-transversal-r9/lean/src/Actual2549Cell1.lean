import Actual2549Nested
import U4Node1_0
import U4Node1_1
import U4Node1_2
import U4Node1_3
import U4Node1_4
import U4Node1_5
namespace ShanDenseSearch.Split2549
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell1 : cutAt 4 (cells 1) 1 = false := by
  apply subcover (is := []) 1
  intro j h
  have hlen : (levels [1]).length = 6 := by decide +kernel
  rw [hlen] at h
  have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases c with hj|hj|hj|hj|hj|hj <;> subst j
  · exact nd1_0
  · exact nd1_1
  · exact nd1_2
  · exact nd1_3
  · exact nd1_4
  · exact nd1_5
#print axioms cell1
end ShanDenseSearch.Split2549
