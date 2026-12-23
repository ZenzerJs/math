import Actual2549Nested
import U4Node4_0
import U4Node4_1
import U4Node4_2
import U4Node4_3
import U4Node4_4
import U4Node4_5
namespace ShanDenseSearch.Split2549
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cell4 : cutAt 4 (cells 1) 4 = false := by
  apply subcover (is := []) 4
  intro j h
  have hlen : (levels [4]).length = 6 := by decide +kernel
  rw [hlen] at h
  have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases c with hj|hj|hj|hj|hj|hj <;> subst j
  · exact nd4_0
  · exact nd4_1
  · exact nd4_2
  · exact nd4_3
  · exact nd4_4
  · exact nd4_5
#print axioms cell4
end ShanDenseSearch.Split2549
