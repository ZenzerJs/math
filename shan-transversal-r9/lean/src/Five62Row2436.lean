import Five62Branch0
import Five62Branch1
import Five62Branch2
import Five62Branch3
import Five62Branch4
import Five62Branch5
import Five62Branch6
namespace ShanDenseSemantics.FanoMinus.Five62
open ShanDenseSearch
theorem five_row_24_3_6 : turboRow 5 24 3 6 = false := by
  apply turboRow5_false_of_parts (m:=24) (u:=3) (w:=6) (d:=1)
  intro i hi
  have hLen : (fiveParts 3 6).length = 1 := by decide +kernel
  rw [hLen] at hi
  have hz : i=0 := by omega
  subst i
  rw [pin2436]
  simp only [List.any_cons,List.any_nil,branch0,branch1,branch2,branch3,branch4,branch5,branch6,Bool.false_or]
#print axioms five_row_24_3_6
end ShanDenseSemantics.FanoMinus.Five62
