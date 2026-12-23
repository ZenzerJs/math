import B51ThreeCommon5533R0
import B51ThreeCommon5533R1
import B51ThreeCommon5533R2
import B51ThreeCommon5533R3
set_option autoImplicit false
namespace B51ThreeCommon
open B51Zero B51ThreeLoose
theorem common5533_numeric_excluded {C D A B : List Nat}
    (hC : C∈common5533Reps) (hD : D∈common5533Partners C)
    (hA : A∈common5533Full C D) (hB : B∈common5533Full C D) (hAB : looseApart A B=true)
    (hCAB : commonRainbowThree C A B=false) (hDAB : commonRainbowThree D A B=false) : False := by
  have hc : C=commonShortC0∨C=commonShortC1∨C=commonShortC2∨C=commonShortC3 := by
    simpa [common5533Reps,commonShortC0,commonShortC1,commonShortC2,commonShortC3] using hC
  rcases hc with rfl|rfl|rfl|rfl
  · exact common5533_rep0 hD hA hB hAB hCAB hDAB
  · exact common5533_rep1 hD hA hB hAB hCAB hDAB
  · exact common5533_rep2 hD hA hB hAB hCAB hDAB
  · exact common5533_rep3 hD hA hB hAB hCAB hDAB
#print axioms common5533_numeric_excluded
end B51ThreeCommon
