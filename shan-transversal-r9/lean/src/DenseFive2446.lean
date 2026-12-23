import DenseFive2446Leaf0
import DenseFive2446Leaf1
import DenseFive2446Leaf2
import DenseFive2446Leaf3
import DenseFive2446Leaf4
import DenseFive2446Leaf5
import DenseFive2446Leaf6
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
theorem five_row_24_4_6 : turboRow 5 24 4 6 = false := by
  apply turboRow5_false_of_parts (d:=1)
  intro i hi
  have hLen : (fiveParts 4 6).length = 1 := by decide +kernel
  rw [hLen] at hi
  have hz : i = 0 := by omega
  subst i
  rw [pin2446]
  simp only [List.any_cons,List.any_nil,q0False,q1False,q2False,q3False,q4False,q5False,q6False,Bool.false_or]
#print axioms five_row_24_4_6
end ShanDenseSemantics.FanoMinus
