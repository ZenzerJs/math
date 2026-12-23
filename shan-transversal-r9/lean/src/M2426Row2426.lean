import M2426CutProof0
import M2426CutProof1
import M2426CutProof2
import M2426CutProof3
import M2426CutProof4
import M2426CutProof5
import M2426CutProof6
namespace ShanDenseSemantics.FanoMinus.M2426Next
open ShanDenseSearch
theorem five_row_24_2_6 : turboRow 5 24 2 6 = false := by
  apply turboRow5_false_of_parts (m:=24) (u:=2) (w:=6) (d:=1)
  intro i hi
  have hLen : (fiveParts 2 6).length = 1 := by decide +kernel
  rw [hLen] at hi
  have hz : i=0 := by omega
  subst i
  rw [pin2426]
  simp only [List.any_cons,List.any_nil,good0,good1,good2,good3,good4,good5,good6,Bool.false_or]
#print axioms five_row_24_2_6
end ShanDenseSemantics.FanoMinus.M2426Next
