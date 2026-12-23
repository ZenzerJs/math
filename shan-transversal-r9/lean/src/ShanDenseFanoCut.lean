import ShanDenseFanoSplit

namespace ShanDenseSearch

structure CutState where
  fuel : Nat
  old : List Mask
  slots : List Slot
  nf : Nat
  na : Nat

def cutEval (cap : Nat) (s : CutState) : Bool :=
  search cap s.fuel s.old s.slots s.nf s.na

def cutStep (cap : Nat) (s : CutState) : Sum Bool (List CutState) :=
  if s.nf + s.na == 0 then .inl (minDegree s.old)
  else
    match s.fuel, s.slots with
    | f + 1, (k, opts) :: more =>
      if enough s.old ((k, opts) :: more) s.nf s.na then
        let actions := if (if k then s.nf else s.na) == 0 then [] else
          (opts.filter (admissible cap s.old)).map fun t =>
            { fuel := f, old := t :: s.old, slots := trim cap s.old t more,
              nf := if k then s.nf - 1 else s.nf, na := if k then s.na else s.na - 1 }
        .inr (actions ++ [{ s with fuel := f, slots := more }])
      else .inl false
    | _, _ => .inl false

def cutStepEval (cap : Nat) : Sum Bool (List CutState) → Bool
  | .inl b => b
  | .inr next => next.any (cutEval cap)

theorem cutStep_correct (cap : Nat) (s : CutState) :
    cutStepEval cap (cutStep cap s) = cutEval cap s := by
  rcases s with ⟨fuel,old,slots,nf,na⟩
  by_cases hz : nf + na = 0
  · have hf : nf = 0 := by omega
    have ha : na = 0 := by omega
    simp [cutStep,cutStepEval,cutEval,hf,ha,search]
  · have hpos : 0 < nf + na := by omega
    cases fuel with
    | zero => cases nf <;> cases na <;> simp_all [cutStep,cutStepEval,cutEval,search]
    | succ fuel =>
      cases slots with
      | nil => cases nf <;> cases na <;> simp_all [cutStep,cutStepEval,cutEval,search]
      | cons a more =>
        rcases a with ⟨k,opts⟩
        simp only [cutStep, cutEval, beq_iff_eq, hz, ↓reduceIte]
        rw [search_cons_of_pos hpos]
        by_cases he : enough old ((k, opts) :: more) nf na = true
        · by_cases hn : (if k then nf else na) = 0
          · simp [he, hn, cutStepEval, cutEval]
          · have hp : (if k then nf else na) > 0 := by omega
            simp [he, hn, hp, cutStepEval, cutEval, List.any_filter]
        · have hfalse : enough old ((k, opts) :: more) nf na = false := by
            cases h : enough old ((k, opts) :: more) nf na <;> simp_all
          simp [hfalse, cutStepEval]

def frontier (cap : Nat) : Nat → CutState → List CutState
  | 0, s => [s]
  | n+1, s =>
    match cutStep cap s with
    | .inl true => [s]
    | .inl false => []
    | .inr children => children.flatMap (frontier cap n)

theorem frontier_correct (cap depth : Nat) (s : CutState) :
  (frontier cap depth s).any (cutEval cap) = cutEval cap s := by
  induction depth generalizing s with
  | zero => simp [frontier]
  | succ depth ih =>
    cases hs : cutStep cap s with
    | inl b =>
      cases b <;> simp [frontier, hs, ← cutStep_correct cap s, cutStepEval]
    | inr next =>
      simp only [frontier, hs, List.any_flatMap, ih]
      rw [← cutStep_correct cap s, hs, cutStepEval]

def fanoPartState (m u w i : Nat) : Option CutState := do
  let seed := aSeed u ++ fanoSeed
  let part ← (fanoParts u w)[i]?
  let L := part.map (fun (k, o) => (k, o.filter (admissible 4 seed)))
  return {fuel := L.length, old := seed, slots := L, nf := w, na := m - 4 - u - w}

def fanoCut (m u w i depth : Nat) : List CutState :=
  match fanoPartState m u w i with
  | none => []
  | some s => frontier 4 depth s

theorem fanoCut_correct (m u w i depth : Nat) :
    fanoPart m u w i = (seedOK 4 (aSeed u ++ fanoSeed) &&
      (fanoCut m u w i depth).any (cutEval 4)) := by
  unfold fanoPart fanoCut fanoPartState
  cases hp : (fanoParts u w)[i]? with
  | none => simp
  | some s => simp [frontier_correct, cutEval, run]

def cutAt (cap : Nat) (L : List CutState) (j : Nat) : Bool :=
  match L[j]? with
  | none => false
  | some s => cutEval cap s

theorem cutAny_false {cap : Nat} {L : List CutState}
    (h : ∀ j < L.length, cutAt cap L j = false) :
    L.any (cutEval cap) = false := by
  apply List.any_eq_false.mpr
  intro s hs hs'
  obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hs
  have hx := h j hj
  unfold cutAt at hx
  have hget : L[j]? = some s := List.getElem?_eq_some_iff.mpr ⟨hj,heq⟩
  rw [hget] at hx
  simp [hs'] at hx

#print axioms cutAny_false
#print axioms cutStep_correct
#print axioms frontier_correct
#print axioms fanoCut_correct
end ShanDenseSearch

