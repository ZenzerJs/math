import B51ThreeCommon5444Norm0Proof
import B51ThreeCommon5444Norm1Proof
import B51ThreeCommon5444Norm2Proof
set_option autoImplicit false
set_option maxRecDepth 100000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

def pinSecondReps (A : List Nat) : List (List Nat) :=
    if A=pin0A then pin0BR else if A=pin1A then pin1BR else pin2BR
theorem pinFirst_split {A : List Nat} (hA : A∈pinFirstReps) : A=pin0A∨A=pin1A∨A=pin2A := by
  simpa only [pinFirstReps,pin0A,pin1A,pin2A,List.mem_cons,List.not_mem_nil,or_false] using hA
theorem pinSecond_normalize {A B : List Nat} (hA : A∈pinFirstReps) (hB : B∈pinSecondPool A) :
    ∃ S P,S∈pinSecondReps A ∧ permOK P=true ∧
      ((commonTriples.map (commonMoveTripleMask P)).Perm commonTriples) ∧
      sameSet (A.map (remask P)) A=true ∧ sameSet (B.map (remask P)) S=true := by
  rcases pinFirst_split hA with rfl|rfl|rfl
  · exact pinSecondIso_sound pin0SecondRows_eq pin0SecondRows_ok hB
  · exact pinSecondIso_sound pin1SecondRows_eq pin1SecondRows_ok hB
  · exact pinSecondIso_sound pin2SecondRows_eq pin2SecondRows_ok hB

theorem pin_normalized_terminal {A B C D : List Nat}
    (hA : A∈pinFirstReps) (hB : B∈pinSecondReps A)
    (hC : C∈pinNear) (hD : D∈pinNear)
    (hAC : looseApart A C=true) (hAD : looseApart A D=true)
    (hBC : looseApart B C=true) (hBD : looseApart B D=true) (hCD : looseApart C D=true)
    (hBCcov : outsideLeafCover B C=true) (hBDcov : outsideLeafCover B D=true)
    (hCDcov : outsideLeafCover C D=true)
    (hABC : commonRainbowThree A B C=false) (hABD : commonRainbowThree A B D=false) :
    ∃ C' D', sameSet C C'=true ∧ sameSet D D'=true ∧ pinTerminal A B C' D'=true := by
  have go {R : List (List Nat)} {T : List PinNearRow} (hEq : T.map Prod.fst=R)
      (hCert : T.all (pinRowOK pinNearBits A)=true) (hBr : B∈R) :
      ∃ C' D', sameSet C C'=true ∧ sameSet D D'=true ∧ pinTerminal A B C' D'=true := by
    rw [←hEq,List.mem_map] at hBr
    obtain ⟨⟨Br,W,E⟩,hr,he⟩ := hBr
    change Br=B at he
    subst Br
    exact pinRow_sound pinNearBits_eq (List.all_eq_true.mp hCert _ hr)
      hC hD hAC hAD hBC hBD hCD hBCcov hBDcov hCDcov hABC hABD
  rcases pinFirst_split hA with rfl|rfl|rfl
  · exact go pin0Proof_eq pin0Proof_ok hB
  · exact go pin1Proof_eq pin1Proof_ok hB
  · exact go pin2Proof_eq pin2Proof_ok hB
#print axioms pinFirst_normalize
#print axioms pinSecond_normalize
#print axioms pin_normalized_terminal
end B51ThreeCommon
