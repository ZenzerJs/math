import Actual2549Nested
import U4Node0_0
import U4Node0_1
import U4Node0_2
import U4Node0_3
import U4Node0_4
import U4Node0_5
namespace ShanDenseSearch.Split2549
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell0 : cutAt 4 (cells 1) 0 = false := by
  apply subcover (is := []) 0
  intro j h
  have hlen : (levels [0]).length = 6 := by decide +kernel
  rw [hlen] at h
  have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases c with hj|hj|hj|hj|hj|hj <;> subst j
  · exact nd0_0
  · exact nd0_1
  · exact nd0_2
  · exact nd0_3
  · exact nd0_4
  · exact nd0_5
#print axioms cell0
end ShanDenseSearch.Split2549
