import Actual2549Length
import Actual2549Cell0
import Actual2549Cell1
import Actual2549Cell2
import Actual2549Cell3
import Actual2549Cell4
import Actual2549Cell5
import Actual2549Cell6
namespace ShanDenseSearch.Split2549
theorem row_false : fanoRow 25 4 9 = false := by
  apply close 1
  intro i hi
  rw [count1] at hi
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases c with h|h|h|h|h|h|h <;> subst i
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
#print axioms row_false
end ShanDenseSearch.Split2549
