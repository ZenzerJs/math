import PaschV17Join

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSearch

/-- A side hits four of six domains, not every domain. -/
inductive SidePick : List (List Mask) → List Mask → Prop
  | nil : SidePick [] []
  | skip {o L ts} : SidePick L ts → SidePick (o :: L) ts
  | take {o L t ts} : t ∈ o → SidePick L ts → SidePick (o :: L) (t :: ts)

theorem sidePick_of_fits {L Z} (h : Fits L Z) (g : Mask → Bool) :
    SidePick (activeSlots g L) (picked g Z) := by
  induction h with
  | nil => exact .nil
  | @skip L Z a h ih =>
    obtain ⟨k,o⟩ := a
    cases hk : keep g k o with
    | false => simpa only [activeSlots, hk, Bool.false_eq_true, ↓reduceIte] using ih
    | true => simpa only [activeSlots, hk, ↓reduceIte] using SidePick.skip (o := o.filter g) ih
  | @take L Z k o t hm h ih =>
    cases ht : (k == false && g t) with
    | true =>
      have hg := (Bool.and_eq_true_iff.mp ht).2
      have ho := List.any_eq_true.mpr ⟨t,hm,hg⟩
      have hk : keep g k o = true := by simp [keep, (Bool.and_eq_true_iff.mp ht).1, ho]
      simpa only [activeSlots,picked,ht,hk,↓reduceIte] using
        SidePick.take (List.mem_filter.mpr ⟨hm,hg⟩) ih
    | false =>
      cases hk : keep g k o with
      | false => simpa only [activeSlots,picked,ht,hk,Bool.false_eq_true,↓reduceIte] using ih
      | true => simpa only [activeSlots,picked,ht,hk,Bool.false_eq_true,↓reduceIte] using
          SidePick.skip (o := o.filter g) ih

theorem picked_length (g : Mask → Bool) (Z : List (Bool × Mask)) :
    (picked g Z).length = pCount Z false g := by
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    rw [pCount_cons_exact]
    cases ht : (k == false && g t) with
    | false => simpa only [picked, ht, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih
    | true => simp only [picked, ht, ↓reduceIte, List.length_cons, ih]

theorem leftSlots_exact :
    activeSlots inLeft (paschSlots []) = LeftS0.map Prod.snd := by
  decide +kernel

theorem rightSlots_exact :
    activeSlots inRight (paschSlots []) = RightS0.map Prod.snd := by
  decide +kernel

theorem bb_u2_v17_sides_and_cross {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 17 H D E) :
    ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
      SidePick (LeftS0.map Prod.snd) (picked inLeft Z) ∧
      (picked inLeft Z).length = 4 ∧
      SidePick (RightS0.map Prod.snd) (picked inRight Z) ∧
      (picked inRight Z).length = 4 ∧
      Fill crossSlots (picked inRest Z) ∧
      (paschPartialSeed [] ++ Z.map Prod.snd).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H) := by
  obtain ⟨_, Z, hFit, hPerm, hL, hR, hC, hm, hn⟩ := bb_u2_v17_exact_counts h
  have hc := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hf := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full hc hm hn (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hEq : pCount Z false inRest =
      sCount ((paschSlots []).map fun (k,o) =>
        (k,o.filter (admissible 4 (paschPartialSeed [])))) false inRest :=
    hC.trans restCap17.symm
  have hFill := fill_of_equal_count hf inRest hEq
  rw [seedFilteredInRest_exact] at hFill
  exact ⟨Z, hFit, hPerm, leftSlots_exact ▸ sidePick_of_fits hFit inLeft,
    (picked_length inLeft Z).trans hL, rightSlots_exact ▸ sidePick_of_fits hFit inRight,
    (picked_length inRight Z).trans hR, hFill, hn, hm⟩

#print axioms bb_u2_v17_sides_and_cross
end ShanDenseSemantics.Pasch25U2W0Audit.Next
