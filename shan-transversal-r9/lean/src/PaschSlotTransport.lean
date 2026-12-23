import PaschV17Grouped

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSearch

theorem SidePick.mapMasks {L : List (List Mask)} {ts : List Mask} (p : SidePick L ts)
    (f : Mask → Mask) : SidePick (L.map (List.map f)) (ts.map f) := by
  induction p with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | take ht _ ih => exact .take (List.mem_map.mpr ⟨_, ht, rfl⟩) ih

theorem SidePick.permDomains {L K : List (List Mask)} (p : L.Perm K) :
    ∀ {ts}, SidePick L ts → ∃ ys, SidePick K ys ∧ ys.Perm ts := by
  induction p with
  | nil =>
    intro ts h
    cases h
    exact ⟨[], .nil, .nil⟩
  | cons o _ ih =>
    intro ts h
    cases h with
    | skip h =>
      obtain ⟨ys, hp, hperm⟩ := ih h
      exact ⟨ys, .skip hp, hperm⟩
    | take ht h =>
      obtain ⟨ys, hp, hperm⟩ := ih h
      exact ⟨_, .take ht hp, hperm.cons _⟩
  | swap x y suffix =>
    intro ts h
    cases h with
    | skip h =>
      cases h with
      | skip h => exact ⟨_, .skip (.skip h), .refl _⟩
      | take ht h => exact ⟨_, .take ht (.skip h), .refl _⟩
    | take ht h =>
      cases h with
      | skip h => exact ⟨_, .skip (.take ht h), .refl _⟩
      | take hp h => exact ⟨_, .take hp (.take ht h), .swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    intro ts h
    obtain ⟨ys, hY, hP⟩ := ih₁ h
    obtain ⟨zs, hZ, hQ⟩ := ih₂ hY
    exact ⟨zs,hZ,hQ.trans hP⟩

def normSlot (o : List Mask) := o.mergeSort (fun a b => a ≤ b)

theorem sidePick_norm (L : List (List Mask)) (ts : List Mask) :
    SidePick (L.map normSlot) ts ↔ SidePick L ts := by
  induction L generalizing ts with
  | nil => rfl
  | cons o L ih =>
    constructor
    · intro h
      rw [List.map_cons] at h
      cases h with
      | skip h => exact .skip ((ih _).mp h)
      | take ht h => exact .take (List.mem_mergeSort.mp ht) ((ih _).mp h)
    · intro h
      cases h with
      | skip h => exact .skip ((ih _).mpr h)
      | take ht h => exact .take (List.mem_mergeSort.mpr ht) ((ih _).mpr h)

theorem transportSidePick {L K : List (List Mask)} {ts : List Mask} (h : SidePick L ts)
    (f : Mask → Mask) (hp : ((L.map (List.map f)).map normSlot).Perm (K.map normSlot)) :
    ∃ ys, SidePick K ys ∧ ys.Perm (ts.map f) := by
  have hNorm := (sidePick_norm _ _).mpr (h.mapMasks f)
  obtain ⟨ys,hY,hP⟩ := SidePick.permDomains hp hNorm
  exact ⟨ys,(sidePick_norm _ _).mp hY,hP⟩

theorem Fill.toSidePick {L : List (List Mask)} {ts : List Mask} (h : Fill L ts) :
    SidePick L ts := by
  induction h with
  | nil => exact .nil
  | cons ht _ ih => exact .take ht ih

private theorem pick_le {L : List (List Mask)} {ts : List Mask} (h : SidePick L ts) :
    ts.length ≤ L.length := by induction h <;> simp_all <;> omega

theorem SidePick.fillOfLength {L : List (List Mask)} {ts : List Mask} (h : SidePick L ts)
    (hlen : ts.length = L.length) : Fill L ts := by
  induction h with
  | nil => exact .nil
  | skip h _ =>
    have hk := pick_le h
    simp only [List.length_cons] at hlen
    omega
  | take ht _ ih =>
    exact .cons ht (ih (Nat.succ.inj hlen))

private theorem fill_len {L : List (List Mask)} {ts : List Mask} (h : Fill L ts) :
    ts.length = L.length := by induction h <;> simp_all

theorem transportFill {L K : List (List Mask)} {ts : List Mask} (h : Fill L ts)
    (f : Mask → Mask) (hp : ((L.map (List.map f)).map normSlot).Perm (K.map normSlot)) :
    ∃ ys, Fill K ys ∧ ys.Perm (ts.map f) := by
  obtain ⟨ys,hY,hP⟩ := transportSidePick h.toSidePick f hp
  refine ⟨ys,hY.fillOfLength ?_,hP⟩
  have ha : ys.length = ts.length := by simpa only [List.length_map] using hP.length_eq
  have hb : L.length = K.length := by simpa only [List.length_map] using hp.length_eq
  exact ha.trans ((fill_len h).trans hb)

#print axioms transportSidePick
#print axioms transportFill
end ShanDenseSemantics.Pasch25U2W0Audit.Next
