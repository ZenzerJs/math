import PaschV17Sides
import PaschU2OutsideCounts
namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.U2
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

private theorem tagsTrueOnF : (paschSlots []).all
    (fun a => a.2.all (fun t => hasTwoOn paschF t == a.1)) = true := by decide +kernel

theorem tag_of_fit {Z} (hf : Fits (paschSlots []) Z) {k : Bool} {t : Nat} (hz : (k,t) ∈ Z) :
    hasTwoOn paschF t = k := by
  obtain ⟨o,ho,ht⟩ := fits_mem_slot hf hz
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp tagsTrueOnF (k,o) ho) t ht)

theorem bb_u2_any_grouped_witness {m w v : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w v H D E) :
    ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
    ∃ L R C : List Mask,
      L = picked inLeft Z ∧ R = picked inRight Z ∧ C = picked inRest Z ∧
      SidePick (LeftS0.map Prod.snd) L ∧ L.length = 4 ∧
      SidePick (RightS0.map Prod.snd) R ∧ R.length = 4 ∧
      SidePick crossSlots C ∧ v = 8 + C.length ∧
      (∀ t ∈ L ++ R ++ C, hasTwoOn paschF t = false) ∧
      (paschPartialSeed [] ++ L ++ R ++ C).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ L ++ R ++ C, e ∈ H) := by
  have hd := h.pureCount
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
  obtain ⟨Z,hFit,hP,hl,hr,_,_,hv⟩ := Outside.bb_u2_outside_counts h
  have perm := (hP.append_left (paschPartialSeed [])).trans h.perm
  have hn := perm.symm.nodup h.nodup
  have hm : ∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H :=
    fun _ he => perm.mem_iff.mp he
  have hc := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have hf := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full hc hm hn (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hCP : SidePick crossSlots (picked inRest Z) := by
    rw [← seedFilteredInRest_exact]
    exact sidePick_of_fits hf inRest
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
  have hClass : ∀ t ∈ L ++ R ++ C, hasTwoOn paschF t = false := by
    intro t ht
    rcases List.mem_append.mp ht with hq|hc'
    · rcases List.mem_append.mp hq with hl'|hr'
      · exact tag_of_fit hFit (tagged_side_mem inLeft Z t hl').1
      · exact tag_of_fit hFit (tagged_side_mem inRight Z t hr').1
    · exact tag_of_fit hFit (tagged_side_mem inRest Z t hc').1
  refine ⟨Z,hFit,hP,L,R,C,rfl,rfl,rfl,
    leftSlots_exact ▸ sidePick_of_fits hFit inLeft,(picked_length _ _).trans hl,
    rightSlots_exact ▸ sidePick_of_fits hFit inRight,(picked_length _ _).trans hr,
    hCP,?_,hClass,?_,?_⟩
  · change v = 8 + (picked inRest Z).length
    rw [picked_length]
    exact hv
  · simp only [List.append_assoc] at *
    exact List.nodup_append.mpr ⟨hSn, hgroup, fun a ha b hb => hSZ a ha b (hsub b hb)⟩
  · simp only [List.append_assoc] at *
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hm a (List.mem_append.mpr (.inl ha))
    · exact hm a (List.mem_append.mpr (.inr (hsub a ha)))

theorem bb_u2_any_grouped {m w v : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w v H D E) :
    ∃ L R C : List Mask, SidePick (LeftS0.map Prod.snd) L ∧ L.length = 4 ∧
      SidePick (RightS0.map Prod.snd) R ∧ R.length = 4 ∧
      SidePick crossSlots C ∧ v = 8 + C.length ∧
      (∀ t ∈ L ++ R ++ C, hasTwoOn paschF t = false) ∧
      (paschPartialSeed [] ++ L ++ R ++ C).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ L ++ R ++ C, e ∈ H) := by
  obtain ⟨_,_,_,L,R,C,_,_,_,hs,hl,hs',hr,hc,hv,hclass,hN,hM⟩ := bb_u2_any_grouped_witness h
  exact ⟨L,R,C,hs,hl,hs',hr,hc,hv,hclass,hN,hM⟩
#print axioms bb_u2_any_grouped
end ShanDenseSemantics.Pasch25U2W0Audit.Next.U2
