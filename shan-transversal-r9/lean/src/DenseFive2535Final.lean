import DenseFive2535Split0
import DenseFive2535Split1
import DenseFive2535Split2
import DenseFive2535Split3
import DenseFive2535Split4
import DenseFive2535Split5
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem five_row_25_3_5 : turboRow 5 25 3 5 = false := by
  apply turboRow5_false_of_parts (m:=25) (u:=3) (w:=5) (d:=1)
  intro i hi
  have hLen : (fiveParts 3 5).length = 6 := by decide +kernel
  rw [hLen] at hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact row2535split0
  · exact row2535split1
  · exact row2535split2
  · exact row2535split3
  · exact row2535split4
  · exact row2535split5
#print axioms five_row_25_3_5
end ShanDenseSemantics.FanoMinus
