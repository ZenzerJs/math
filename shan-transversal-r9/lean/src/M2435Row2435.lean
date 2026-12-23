import M2435Part0
import M2435Part1
import M2435Part2
import M2435Part3
import M2435Part4
import M2435Part5
namespace ShanDenseSemantics.FanoMinus.M2435N
open ShanDenseSearch
theorem five_row_24_3_5 : turboRow 5 24 3 5 = false := by
  apply turboRow5_false_of_parts (m:=24) (u:=3) (w:=5) (d:=1)
  intro i hi
  have hLen : (fiveParts 3 5).length = 6 := by decide +kernel
  rw [hLen] at hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowPart0
  · exact rowPart1
  · exact rowPart2
  · exact rowPart3
  · exact rowPart4
  · exact rowPart5
#print axioms five_row_24_3_5
end ShanDenseSemantics.FanoMinus.M2435N
