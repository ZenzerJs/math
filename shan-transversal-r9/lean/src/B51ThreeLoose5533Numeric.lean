import B51ThreeLoose5533R0
import B51ThreeLoose5533R1
import B51ThreeLoose5533R2
import B51ThreeLoose5533R3
import B51ThreeLoose5533R4
import B51ThreeLoose5533R5
set_option autoImplicit false
namespace B51ThreeLoose
open B51Zero
theorem loose5533_numeric_excluded {C D A B : List Nat}
    (hC : C∈loose5533Reps) (hD : D∈loose5533Partners C)
    (hA : A∈loose5533Full C D) (hB : B∈loose5533Full C D) (hAB : looseApart A B=true)
    (hCAB : looseRainbowThree C A B=false) (hDAB : looseRainbowThree D A B=false) : False := by
  have hc : C=shortC0∨C=shortC1∨C=shortC2∨C=shortC3∨C=shortC4∨C=shortC5 := by
    simpa [loose5533Reps,shortC0,shortC1,shortC2,shortC3,shortC4,shortC5] using hC
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact loose5533_rep0 hD hA hB hAB hCAB hDAB
  · exact loose5533_rep1 hD hA hB hAB hCAB hDAB
  · exact loose5533_rep2 hD hA hB hAB hCAB hDAB
  · exact loose5533_rep3 hD hA hB hAB hCAB hDAB
  · exact loose5533_rep4 hD hA hB hAB hCAB hDAB
  · exact loose5533_rep5 hD hA hB hAB hCAB hDAB
#print axioms loose5533_numeric_excluded
end B51ThreeLoose
