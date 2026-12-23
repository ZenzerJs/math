import B51ThreeLoose5543R0
import B51ThreeLoose5543R1
import B51ThreeLoose5543R2
import B51ThreeLoose5543R3
import B51ThreeLoose5543R4
import B51ThreeLoose5543R5
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeLoose
open B51Zero ShanRankNineArithmetic.B51Geometry

def nh5543NearReps (C : List Nat) : List (List Nat) :=
  if C=nh0C then nh0Near else if C=nh1C then nh1Near else if C=nh2C then nh2Near else if C=nh3C then nh3Near else if C=nh4C then nh4Near else nh5Near
theorem nh5543_rep_split {C : List Nat} (hC : C∈loose5533Reps) :
    C=nh0C∨C=nh1C∨C=nh2C∨C=nh3C∨C=nh4C∨C=nh5C := by
  simpa only [loose5533Reps,nh0C,nh1C,nh2C,nh3C,nh4C,nh5C,List.mem_cons,List.not_mem_nil,or_false] using hC

theorem nh5543_partner_normalize {C D : List Nat} (hC : C∈loose5533Reps) (hD : D∈nh5543Partners C) :
    ∃ S P,S∈nh5543NearReps C ∧ permOK P=true ∧
      ((looseTriples.map (commonMoveTripleMask P)).Perm looseTriples) ∧
      sameSet (C.map (remask P)) C=true ∧ sameSet (D.map (remask P)) S=true := by
  rcases nh5543_rep_split hC with rfl|rfl|rfl|rfl|rfl|rfl
  · exact nh5543_normalize_rows nh0Iso_eq nh0Iso_ok hD
  · exact nh5543_normalize_rows nh1Iso_eq nh1Iso_ok hD
  · exact nh5543_normalize_rows nh2Iso_eq nh2Iso_ok hD
  · exact nh5543_normalize_rows nh3Iso_eq nh3Iso_ok hD
  · exact nh5543_normalize_rows nh4Iso_eq nh4Iso_ok hD
  · exact nh5543_normalize_rows nh5Iso_eq nh5Iso_ok hD

theorem nh5543_normalized_rainbow {C D A B : List Nat}
    (hC : C∈loose5533Reps) (hD : D∈nh5543NearReps C)
    (hA : A∈loose5533Full C D) (hB : B∈loose5533Full C D)
    (hAB : looseApart A B=true) (hCAB : looseRainbowThree C A B=false)
    (hDAB : looseRainbowThree D A B=false) : B51ThreeCommon.pinRainbow A B C D=true := by
  rcases nh5543_rep_split hC with rfl|rfl|rfl|rfl|rfl|rfl
  · exact nh5543_partner_sound nh0W_eq nh0W_ok hD hA hB hAB hCAB hDAB
  · exact nh5543_partner_sound nh1W_eq nh1W_ok hD hA hB hAB hCAB hDAB
  · exact nh5543_partner_sound nh2W_eq nh2W_ok hD hA hB hAB hCAB hDAB
  · exact nh5543_partner_sound nh3W_eq nh3W_ok hD hA hB hAB hCAB hDAB
  · exact nh5543_partner_sound nh4W_eq nh4W_ok hD hA hB hAB hCAB hDAB
  · exact nh5543_partner_sound nh5W_eq nh5W_ok hD hA hB hAB hCAB hDAB
#print axioms nh5543_partner_normalize
#print axioms nh5543_normalized_rainbow
end B51ThreeLoose
