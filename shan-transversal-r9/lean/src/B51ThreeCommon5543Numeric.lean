import B51ThreeCommon5543R0Proof
import B51ThreeCommon5543R1Proof
import B51ThreeCommon5543R2Proof
import B51ThreeCommon5543R3Proof
import B51ThreeCommon5543R4Proof
import B51ThreeCommon5543R5Proof
import B51ThreeCommon5543R6Proof
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

def cn5543NearReps (C : List Nat) : List (List Nat) :=
  if C=cn0C then cn0Near else if C=cn1C then cn1Near else if C=cn2C then cn2Near else if C=cn3C then cn3Near else if C=cn4C then cn4Near else if C=cn5C then cn5Near else cn6Near
theorem cn5543_rep_split {C : List Nat} (hC : C∈cn5543FirstReps) :
    C=cn0C∨C=cn1C∨C=cn2C∨C=cn3C∨C=cn4C∨C=cn5C∨C=cn6C := by
  simpa only [cn5543FirstReps,cn0C,cn1C,cn2C,cn3C,cn4C,cn5C,cn6C,List.mem_cons,List.not_mem_nil,or_false] using hC

theorem cn5543_partner_normalize {C D : List Nat} (hC : C∈cn5543FirstReps) (hD : D∈cn5543Partners C) :
    ∃ S P,S∈cn5543NearReps C ∧ permOK P=true ∧
      ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples) ∧
      sameSet (C.map (remask P)) C=true ∧ sameSet (D.map (remask P)) S=true := by
  rcases cn5543_rep_split hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cn5543_normalize_rows cn0Iso_eq cn0Iso_ok hD
  · exact cn5543_normalize_rows cn1Iso_eq cn1Iso_ok hD
  · exact cn5543_normalize_rows cn2Iso_eq cn2Iso_ok hD
  · exact cn5543_normalize_rows cn3Iso_eq cn3Iso_ok hD
  · exact cn5543_normalize_rows cn4Iso_eq cn4Iso_ok hD
  · exact cn5543_normalize_rows cn5Iso_eq cn5Iso_ok hD
  · exact cn5543_normalize_rows cn6Iso_eq cn6Iso_ok hD

theorem cn5543_normalized_rainbow {C D A B : List Nat}
    (hC : C∈cn5543FirstReps) (hD : D∈cn5543NearReps C)
    (hA : A∈common5533Full C D) (hB : B∈common5533Full C D)
    (hAB : looseApart A B=true) (hCAB : commonRainbowThree C A B=false)
    (hDAB : commonRainbowThree D A B=false) : pinRainbow A B C D=true := by
  rcases cn5543_rep_split hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cn5543_partner_sound cn0W_eq cn0W_ok hD hA hB hAB hCAB hDAB
  · exact cn5543_partner_sound cn1W_eq cn1W_ok hD hA hB hAB hCAB hDAB
  · exact cn5543_partner_sound cn2W_eq cn2W_ok hD hA hB hAB hCAB hDAB
  · exact cn5543_partner_sound cn3W_eq cn3W_ok hD hA hB hAB hCAB hDAB
  · exact cn5543_partner_sound cn4W_eq cn4W_ok hD hA hB hAB hCAB hDAB
  · exact cn5543_partner_sound cn5W_eq cn5W_ok hD hA hB hAB hCAB hDAB
  · exact cn5543_partner_sound cn6W_eq cn6W_ok hD hA hB hAB hCAB hDAB
#print axioms cn5543_first_normalize
#print axioms cn5543_partner_normalize
#print axioms cn5543_normalized_rainbow
end B51ThreeCommon
