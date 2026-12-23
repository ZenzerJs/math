import B51ThreeLoose5533Core
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51ThreeLoose
open B51Zero
def shortC2 : List Nat := [65,130,768]
def shortRows2 : List ShortPartnerRow := []
theorem shortRows2_eq : shortRows2.map Prod.fst=loose5533Partners shortC2 := by decide +kernel
theorem shortRows2_ok : shortRows2.all (shortPartnerOK shortC2)=true := rfl
theorem loose5533_rep2 {D A B : List Nat}
    (hD : D∈loose5533Partners shortC2) (hA : A∈loose5533Full shortC2 D)
    (hB : B∈loose5533Full shortC2 D) (hAB : looseApart A B=true)
    (hCAB : looseRainbowThree shortC2 A B=false) (hDAB : looseRainbowThree D A B=false) : False :=
  shortPartnerRows_sound shortRows2_eq shortRows2_ok hD hA hB hAB hCAB hDAB
#print axioms loose5533_rep2
end B51ThreeLoose
