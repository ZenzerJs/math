import Fano2423OrbitHelper
namespace ShanDenseSearch.Fano2423Orbit

abbrev Witness := Nat × Nat

def prefixesAt (a q r : Mask) : List (List Mask) :=
  if !admissible 4 seed a then [] else
    (choices q).flatMap fun b =>
      if !admissible 4 (a :: seed) b then [] else
        ((choices r).filter (admissible 4 (b :: a :: seed))).map fun c => [a,b,c]

def checkWitnessList (ps : List (List Mask)) (ws : List Witness) : Bool :=
  (ps.length == ws.length) && (List.zipWith checkWitness ps ws).all id

def checkAt (a q r : Mask) (ws : List Witness) : Bool :=
  checkWitnessList (prefixesAt a q r) ws

def AllAt (q r : Mask) : List Mask → List (List Witness) → Prop
  | [], [] => True
  | a :: as, w :: ws => checkAt a q r w = true ∧ AllAt q r as ws
  | _, _ => False

private theorem zipWith_append_of_length {A B C : Type} (f : A → B → C)
    (ps ps' : List A) (ws ws' : List B) (hl : ps.length = ws.length) :
    List.zipWith f (ps ++ ps') (ws ++ ws') =
       List.zipWith f ps ws ++ List.zipWith f ps' ws' := by
  induction ps generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a as ih =>
    cases ws with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.cons_append, List.zipWith_cons_cons, ih _ hl]

private theorem checkWitnessList_append {p p' : List (List Mask)} {w w' : List Witness}
    (h : checkWitnessList p w = true) (h' : checkWitnessList p' w' = true) :
    checkWitnessList (p ++ p') (w ++ w') = true := by
  simp only [checkWitnessList, Bool.and_eq_true, beq_iff_eq] at *
  obtain ⟨hl,ha⟩ := h
  obtain ⟨hl',ha'⟩ := h'
  rw [zipWith_append_of_length _ _ _ _ _ hl]
  simp [hl, hl', List.all_append, ha, ha']

private theorem checked_flatMap {q r : Mask} {as : List Mask} {ws : List (List Witness)}
    (h : AllAt q r as ws) : checkWitnessList (as.flatMap fun a => prefixesAt a q r) ws.flatten = true := by
  induction as generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    cases ws with
    | nil => cases h
    | cons w ws =>
      exact checkWitnessList_append h.1 (ih h.2)

theorem checkRow_of_slices {p q r : Mask} {ws : List (List Witness)}
    (h : AllAt q r (choices p) ws) : checkRow p q r ws.flatten = true :=
  checked_flatMap h

#print axioms checkRow_of_slices
end ShanDenseSearch.Fano2423Orbit
