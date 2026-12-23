import ShanDenseFanoMinusTurboRows
namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch

def fiveParts (u w : Nat) : List (List Slot) :=
  splitF (slots 5 u) w

def fiveFront (m u w i d : Nat) : List CutState :=
  match (fiveParts u w)[i]? with
  | none => []
  | some L => turboLeaves 5 d (seed 5 u) L w (m-5-u-w)

theorem turboRow5_false_of_parts {m u w d : Nat}
    (h : ∀ i < (fiveParts u w).length, (fiveFront m u w i d).any (turboEval 5) = false) :
    turboRow 5 m u w = false := by
  unfold turboRow
  have h' : (fiveParts u w).any (fun L => turboRun 5 (seed 5 u) L w (m-5-u-w)) = false := by
    apply List.any_eq_false.mpr
    intro L hL hTrue
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hL
    have hh := h i hi
    have hGet : (fiveParts u w)[i]? = some L := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
    unfold fiveFront at hh
    rw [hGet,turboLeaves_eval,hTrue] at hh
    contradiction
  change (seedOK 5 (seed 5 u) && (fiveParts u w).any
    (fun L => turboRun 5 (seed 5 u) L w (m-5-u-w))) = false
  rw [h',Bool.and_false]

#print axioms turboRow5_false_of_parts
end ShanDenseSemantics.FanoMinus
