import PaschV17Sides

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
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

private theorem exact_partition (Z : List (Bool × Mask))
    (ho : ∀ t, (false,t) ∈ Z → !(inLeft t && inRight t) = true) :
    pCount Z false (fun _ => true) = pCount Z false inLeft +
      pCount Z false inRight + pCount Z false inRest := by
  induction Z with
  | nil => rfl
  | cons a Z ih =>
    obtain ⟨k,t⟩ := a
    have ht := ih (fun x hx => ho x (List.mem_cons_of_mem _ hx))
    rw [pCount_cons_exact, pCount_cons_exact, pCount_cons_exact, pCount_cons_exact]
    cases k with
    | true => simpa using ht
    | false =>
      have hd := ho t List.mem_cons_self
      cases hl : inLeft t <;> cases hr : inRight t <;>
        simp [inRest,hl,hr] at hd ⊢ <;> omega

def Shapes (l r c : Nat) : Prop :=
  (l=3 ∧ r=4 ∧ c=9) ∨ (l=4 ∧ r=3 ∧ c=9) ∨ (l=4 ∧ r=4 ∧ c=8)

private theorem witness16 {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 16 H D E) :
    ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
      SidePick (LeftS0.map Prod.snd) (picked inLeft Z) ∧
      SidePick (RightS0.map Prod.snd) (picked inRight Z) ∧
      SidePick crossSlots (picked inRest Z) ∧
      Shapes (picked inLeft Z).length (picked inRight Z).length (picked inRest Z).length ∧
      ((picked inRest Z).length = 9 → Fill crossSlots (picked inRest Z)) ∧
      (paschPartialSeed [] ++ Z.map Prod.snd).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H) := by
  have hLen := h.pureCount
  have h0 : D.length = 0 := by omega
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr h0
  have hp : PaschCompletion H [] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  have hv := h.countA
  obtain ⟨Z,hFit,hPerm,hCount⟩ := hp.fits
  obtain ⟨hn,htr,hl,hno,hcap,_,hpm,_,_⟩ := hp
  have coh := coherent_of_semantics htr hl hno hcap
  have perm := (hPerm.append_left (paschPartialSeed [])).trans hpm
  have hm : ∀ e ∈ paschPartialSeed [] ++ Z.map Prod.snd, e ∈ H := fun _ he => perm.mem_iff.mp he
  have nod := perm.symm.nodup hn
  have hL := Nat.le_trans (maxBlock_sound coh inLeft hFit _ hm nod) groupLeft_bound
  have hR := Nat.le_trans (maxBlock_sound coh inRight hFit _ hm nod) groupRight_bound
  have filt := hFit.filters (admissible 4 (paschPartialSeed []))
    (fun z hz => extension_admissible_of_full coh hm nod (List.mem_map.mpr ⟨z,hz,rfl⟩))
  have hRest := fits_count filt false inRest
  rw [restCap17] at hRest
  have hPart := exact_partition Z (fun t ht => no_side_overlap hFit ht)
  have hT := hCount false
  rw [hv] at hT
  have cc : SidePick crossSlots (picked inRest Z) := by
    rw [← seedFilteredInRest_exact]
    exact sidePick_of_fits filt inRest
  have hh : Shapes (picked inLeft Z).length (picked inRight Z).length (picked inRest Z).length := by
    rw [picked_length,picked_length,picked_length]
    unfold Shapes
    omega
  have cf : (picked inRest Z).length = 9 → Fill crossSlots (picked inRest Z) := by
    intro he
    rw [picked_length] at he
    have hf := fill_of_equal_count filt inRest (he.trans restCap17.symm)
    rwa [seedFilteredInRest_exact] at hf
  exact ⟨Z,hFit,hPerm,leftSlots_exact ▸ sidePick_of_fits hFit inLeft,
    rightSlots_exact ▸ sidePick_of_fits hFit inRight,cc,hh,cf,nod,hm⟩

theorem bb_u2_v16_grouped_witness {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 16 H D E) :
    ∃ Z, Fits (paschSlots []) Z ∧ (Z.map Prod.snd).Perm E ∧
    ∃ left right cross : List Mask,
      left = picked inLeft Z ∧ right = picked inRight Z ∧ cross = picked inRest Z ∧
      SidePick (LeftS0.map Prod.snd) left ∧
      SidePick (RightS0.map Prod.snd) right ∧
      SidePick crossSlots cross ∧
      Shapes left.length right.length cross.length ∧
      (cross.length = 9 → Fill crossSlots cross) ∧
      (paschPartialSeed [] ++ left ++ right ++ cross).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ left ++ right ++ cross, e ∈ H) := by
  obtain ⟨Z,hFit,hPerm,hLP,hRP,hCP,hS,hC,hn,hm⟩ := witness16 h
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
  refine ⟨Z,hFit,hPerm,L,R,C,rfl,rfl,rfl,hLP,hRP,hCP,hS,hC,?_,?_⟩
  · simp only [List.append_assoc] at *
    exact List.nodup_append.mpr ⟨hSn, hgroup, fun a ha b hb => hSZ a ha b (hsub b hb)⟩
  · simp only [List.append_assoc] at *
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hm a (List.mem_append.mpr (.inl ha))
    · exact hm a (List.mem_append.mpr (.inr (hsub a ha)))

theorem bb_u2_v16_grouped {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 16 H D E) :
    ∃ left right cross : List Mask,
      SidePick (LeftS0.map Prod.snd) left ∧
      SidePick (RightS0.map Prod.snd) right ∧
      SidePick crossSlots cross ∧
      Shapes left.length right.length cross.length ∧
      (cross.length = 9 → Fill crossSlots cross) ∧
      (paschPartialSeed [] ++ left ++ right ++ cross).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ left ++ right ++ cross, e ∈ H) := by
  obtain ⟨_,_,_,L,R,C,_,_,_,hLP,hRP,hCP,hS,hC,hn,hm⟩ := bb_u2_v16_grouped_witness h
  exact ⟨L,R,C,hLP,hRP,hCP,hS,hC,hn,hm⟩

theorem bb_u2_v16_four_four_eight_of_contact {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 16 H D E)
    (contact : ∀ Z, Fits (paschSlots []) Z → (Z.map Prod.snd).Perm E →
      8 ≤ pCount Z false inLeft + pCount Z false inRight) :
    ∃ left right cross : List Mask,
      SidePick (LeftS0.map Prod.snd) left ∧ left.length = 4 ∧
      SidePick (RightS0.map Prod.snd) right ∧ right.length = 4 ∧
      SidePick crossSlots cross ∧ cross.length = 8 ∧
      (paschPartialSeed [] ++ left ++ right ++ cross).Nodup ∧
      (∀ e ∈ paschPartialSeed [] ++ left ++ right ++ cross, e ∈ H) := by
  obtain ⟨Z,hFits,hP,L,R,C,hLe,hRe,_,hLP,hRP,hCP,hS,_,hN,hM⟩ := bb_u2_v16_grouped_witness h
  have h8 := contact Z hFits hP
  rw [← picked_length, ← picked_length, ← hLe, ← hRe] at h8
  obtain ⟨hL,hR,hC⟩ : L.length = 4 ∧ R.length = 4 ∧ C.length = 8 := by
    unfold Shapes at hS
    omega
  exact ⟨L,R,C,hLP,hL,hRP,hR,hCP,hC,hN,hM⟩

#print axioms bb_u2_v16_grouped
#print axioms bb_u2_v16_four_four_eight_of_contact
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
