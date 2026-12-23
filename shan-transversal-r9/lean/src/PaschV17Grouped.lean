import PaschV17Sides

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next
open ShanDenseSearch

private theorem tagged_side_mem (g : Mask → Bool) (Z : List (Bool × Mask)) (x : Mask)
    (hx : x ∈ picked g Z) : (false,x) ∈ Z ∧ g x = true := by
  induction Z with
  | nil => simp [picked] at hx
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    cases hq : (k == false && g t) with
    | false =>
      simp only [picked, hq, Bool.false_eq_true, ↓reduceIte] at hx
      obtain ⟨hmem,hg⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ hmem, hg⟩
    | true =>
      simp only [picked, hq, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        obtain ⟨hbool,hg⟩ := Bool.and_eq_true_iff.mp hq
        cases k
        · exact ⟨List.mem_cons_self, hg⟩
        · cases hbool
      · obtain ⟨hmem,hg⟩ := ih hx
        exact ⟨List.mem_cons_of_mem _ hmem, hg⟩

private theorem tagged_side_sub (g : Mask → Bool) (Z : List (Bool × Mask)) :
    (picked g Z).Sublist (Z.map Prod.snd) := by
  induction Z with
  | nil => exact List.Sublist.refl _
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    cases ht : (k == false && g t) with
    | true =>
      simpa only [picked,List.map_cons,ht,↓reduceIte] using List.Sublist.cons_cons t ih
    | false =>
      simpa only [picked,List.map_cons,ht,Bool.false_eq_true,↓reduceIte] using
        List.Sublist.cons t ih

private theorem fits_mem_slot {L Z} (h : Fits L Z) {z : Bool × Mask} (hz : z ∈ Z) :
    ∃ o, (z.1,o) ∈ L ∧ z.2 ∈ o := by
  induction h with
  | nil => simp at hz
  | @skip L Z a _ ih =>
    obtain ⟨o,hL,ho⟩ := ih hz
    exact ⟨o, List.mem_cons_of_mem _ hL, ho⟩
  | @take L Z k o t ht _ ih =>
    rcases List.mem_cons.mp hz with hz | hz
    · subst z
      exact ⟨o, List.mem_cons_self, ht⟩
    · obtain ⟨o',hL,ho⟩ := ih hz
      exact ⟨o', List.mem_cons_of_mem _ hL, ho⟩

private theorem sideTest_stock :
    (paschSlots []).all
      (fun a => a.1 || a.2.all (fun t => !(inLeft t && inRight t))) = true := by
  decide +kernel

private theorem no_side_overlap {Z} (h : Fits (paschSlots []) Z) {x : Mask}
    (hx : (false,x) ∈ Z) : !(inLeft x && inRight x) = true := by
  obtain ⟨o,hL,ho⟩ := fits_mem_slot h hx
  have hall := List.all_eq_true.mp sideTest_stock (false,o) hL
  exact List.all_eq_true.mp (show o.all (fun t => !(inLeft t && inRight t)) = true from hall) x ho

theorem bb_u2_v17_grouped {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 17 H D E) :
    ∃ left right cross : List Mask,
      SidePick (LeftS0.map Prod.snd) left ∧ left.length = 4 ∧
      SidePick (RightS0.map Prod.snd) right ∧ right.length = 4 ∧
      Fill crossSlots cross ∧
      (paschPartialSeed [] ++ left ++ right ++ cross).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ left ++ right ++ cross, e ∈ H) := by
  obtain ⟨Z,hFit,_,hLP,hLn,hRP,hRn,hC,hn,hm⟩ := bb_u2_v17_sides_and_cross h
  let L := picked inLeft Z
  let R := picked inRight Z
  let C := picked inRest Z
  let S := paschPartialSeed []
  have hL := tagged_side_sub inLeft Z
  have hR := tagged_side_sub inRight Z
  have hCr := tagged_side_sub inRest Z
  obtain ⟨hSn,hZn,hSZ⟩ := List.nodup_append.mp hn
  have hLR : ∀ a ∈ L, ∀ b ∈ R, a ≠ b := by
    intro a ha b hb hab
    subst b
    have ha' := tagged_side_mem inLeft Z a ha
    have hb' := (tagged_side_mem inRight Z a hb).2
    have hno := no_side_overlap hFit ha'.1
    simp [ha'.2,hb'] at hno
  have hLC : ∀ a ∈ L, ∀ b ∈ C, a ≠ b := by
    intro a ha b hb hab
    subst b
    have ha' := (tagged_side_mem inLeft Z a ha).2
    have hb' := (tagged_side_mem inRest Z a hb).2
    simp [inRest,ha'] at hb'
  have hRC : ∀ a ∈ R, ∀ b ∈ C, a ≠ b := by
    intro a ha b hb hab
    subst b
    have ha' := (tagged_side_mem inRight Z a ha).2
    have hb' := (tagged_side_mem inRest Z a hb).2
    simp [inRest,ha'] at hb'
  have hgroup : (L ++ R ++ C).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hZn.sublist hL, hZn.sublist hR, hLR⟩,
      hZn.sublist hCr, ?_⟩
    intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha
    · exact hLC a ha b hb
    · exact hRC a ha b hb
  have hsub : ∀ a ∈ L ++ R ++ C, a ∈ Z.map Prod.snd := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hL.subset ha
      · exact hR.subset ha
    · exact hCr.subset ha
  refine ⟨L,R,C,hLP,hLn,hRP,hRn,hC,?_,?_⟩
  · simp only [List.append_assoc] at *
    exact List.nodup_append.mpr ⟨hSn, hgroup, fun a ha b hb => hSZ a ha b (hsub b hb)⟩
  · simp only [List.append_assoc] at *
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hm a (List.mem_append.mpr (.inl ha))
    · exact hm a (List.mem_append.mpr (.inr (hsub a ha)))

#print axioms bb_u2_v17_grouped
end ShanDenseSemantics.Pasch25U2W0Audit.Next
