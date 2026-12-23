import B51ThreeLoose5542D0
import B51ThreeLoose5542D1
import B51ThreeLoose5542D2
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace B51ThreeLoose
open B51Zero

theorem loose5542_numeric_excluded_high {D A B C : List Nat}
    (hD : D∈looseOutsideTwo) (hA : A∈looseCandidates D) (hB : B∈looseCandidates D)
    (hHigh : looseColor A=true) (hC : C∈looseNearCandidates D)
    (hAB : ArrowCompatible D A B) (hAC : ArrowCompatible D A C) (hBC : ArrowCompatible D B C)
    (hABC : looseRainbowThree A B C=false) : False := by
  have hH : A∈highCandidates D := List.mem_filter.mpr ⟨hA,hHigh⟩
  have hNe := looseColor_of_compatible hD hA hB hAB
  have hLow : looseColor B=false := by
    cases hb : looseColor B
    · rfl
    · exact False.elim (hNe (hHigh.trans hb.symm))
  have hL : B∈lowCandidates D := List.mem_filter.mpr ⟨hB,by simp [hLow]⟩
  have hD' : D=d0∨D=d1∨D=d2 := by simpa [looseOutsideTwo,d0,d1,d2] using hD
  rcases hD' with rfl|rfl|rfl
  · exact loose5542_d0_high hH hL hC hAB hAC hBC hABC
  · exact loose5542_d1_high hH hL hC hAB hAC hBC hABC
  · exact loose5542_d2_high hH hL hC hAB hAC hBC hABC
#print axioms loose5542_numeric_excluded_high
end B51ThreeLoose
