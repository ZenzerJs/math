import DenseFive2536Leaf0
import DenseFive2536Leaf1
import DenseFive2536Leaf2
import DenseFive2536Leaf3
import DenseFive2536Leaf4
import DenseFive2536Leaf5
import DenseFive2536Leaf6
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
theorem five_row_25_3_6 : turboRow 5 25 3 6 = false := by
  apply turboRow5_false_of_parts (d:=1)
  intro i hi
  have hLen : (fiveParts 3 6).length = 1 := by decide +kernel
  rw [hLen] at hi
  have hz : i = 0 := by omega
  subst i
  rw [pin2536]
  simp only [List.any_cons,List.any_nil,p0False,p1False,p2False,p3False,p4False,p5False,p6False,Bool.false_or]
#print axioms five_row_25_3_6
end ShanDenseSemantics.FanoMinus
