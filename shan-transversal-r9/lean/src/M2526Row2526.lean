import M2526Branch0
import M2526Branch1
import M2526Branch2
import M2526Branch3
import M2526Branch4
import M2526Branch5
import M2526Branch6
namespace ShanDenseSemantics.FanoMinus.M2526Next
open ShanDenseSearch
theorem five_row_25_2_6 : turboRow 5 25 2 6 = false := by
  apply turboRow5_false_of_parts (m:=25) (u:=2) (w:=6) (d:=1)
  intro i hi
  have hLen : (fiveParts 2 6).length = 1 := by decide +kernel
  rw [hLen] at hi
  have hz : i=0 := by omega
  subst i
  rw [pin2526]
  simp only [List.any_cons,List.any_nil,branch0,branch1,branch2,branch3,branch4,branch5,branch6,Bool.false_or]
#print axioms five_row_25_2_6
end ShanDenseSemantics.FanoMinus.M2526Next
