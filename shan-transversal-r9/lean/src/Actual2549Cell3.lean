import Actual2549Nested
import U4Node3_0
import U4Node3_1
import U4Node3_2
import U4Node3_3
import U4Node3_4
import U4Node3_5
namespace ShanDenseSearch.Split2549
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell3 : cutAt 4 (cells 1) 3 = false := by
  apply subcover (is := []) 3
  intro j h
  have hlen : (levels [3]).length = 6 := by decide +kernel
  rw [hlen] at h
  have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases c with hj|hj|hj|hj|hj|hj <;> subst j
  · exact nd3_0
  · exact nd3_1
  · exact nd3_2
  · exact nd3_3
  · exact nd3_4
  · exact nd3_5
#print axioms cell3
end ShanDenseSearch.Split2549
