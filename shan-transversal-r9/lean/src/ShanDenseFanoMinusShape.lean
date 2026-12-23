import ShanDenseFanoMinusTables

namespace ShanDenseSemantics
namespace FanoMinus

theorem three_labels_of_length {L : List Label} (h : L.length=3) :
    ∃ p q r, L=[p,q,r] := by
  cases L with
  | nil => simp at h
  | cons p L =>
      cases L with
      | nil => simp at h
      | cons q L =>
          cases L with
          | nil => simp at h
          | cons r L =>
              have he : L.length=0 := by simp only [List.length_cons] at h; omega
              exact ⟨p,q,r,by rw [List.length_eq_zero_iff.mp he]⟩

theorem core8_exact : ∀ p : Label, p ∈ core8 ↔ 6 ≤ p.val := by decide +kernel

theorem raw8_contains {t : Mask} (ht : triple t) (hHi : ∀ p, bit t p → 6 ≤ p.val) :
    t ∈ raw8 := by
  have hSortable : (List.finRange 14).Pairwise (fun (x y : Label) => x.val < y.val) := by decide +kernel
  have hs : (support t).Pairwise (fun x y => x.val < y.val) := hSortable.filter _
  obtain ⟨p,q,r,hS⟩ := three_labels_of_length ht.2
  have hp : p ∈ core8 := core8_exact p |>.mpr (hHi p (mem_support.mp (hS.symm ▸ List.mem_cons_self)))
  have hq : q ∈ core8 := core8_exact q |>.mpr (hHi q (mem_support.mp (hS.symm ▸ (by simp : q ∈ [p,q,r]))))
  have hr : r ∈ core8 := core8_exact r |>.mpr (hHi r (mem_support.mp (hS.symm ▸ (by simp : r ∈ [p,q,r]))))
  have hSorted : core8.Pairwise (fun x y => x.val < y.val) := by decide +kernel
  rw [hS] at hs
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
  have hPQ : p.val < q.val := h₁ q (by simp)
  have hQR : q.val < r.val := (List.pairwise_cons.mp h₂).1 r (by simp)
  have hPr := (mem_triangleKeys_sorted hSorted).mpr ⟨hp,hq,hr,hPQ,hQR⟩
  have heq := encode_of_support_perm ht.1 (List.Perm.of_eq hS)
  exact List.mem_map.mpr ⟨(p,q,r),hPr,heq.symm⟩

theorem joinOne_of_linear_hit {a b : Mask} (ha : triple a) (hl : oneCommon a b)
    (hHit : ¬ disjoint a b) : joinOne a b = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨Bool.not_eq.mpr (fun h => hHit (disjointB_eq_true.mp h)),(linearPairB_eq_true ha.1).mpr hl⟩

theorem grow_zero (C A : List Mask) : grow C 0 A = [A] := by cases C <;> rfl

theorem grow_complete {L C : List Mask} (hSub : L.Sublist C) (hN : L.Nodup) (A : List Mask)
    (hBefore : ∀ x ∈ L, ∀ y ∈ A, joinOne x y = true)
    (hPair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → joinOne x y = true) :
    ∃ R ∈ grow C L.length A, R.Perm (L ++ A) := by
  induction hSub generalizing A with
  | slnil => exact ⟨A,by simp [grow],.rfl⟩
  | @cons L C x hsub ih =>
      obtain ⟨R,hR,hP⟩ := ih hN A hBefore hPair
      cases hL : L with
      | nil =>
          refine ⟨R,?_,by simpa only [hL] using hP⟩
          have hh : R ∈ grow C 0 A := by simpa only [hL,List.length_nil] using hR
          simpa only [List.length_nil,grow_zero] using hh
      | cons y L =>
          refine ⟨R,?_,by simpa only [hL] using hP⟩
          rw [List.length_cons,grow]
          exact List.mem_append_left _ (by simpa only [hL,List.length_cons] using hR)
  | @cons_cons L C x hsub ih =>
      obtain ⟨hNx,hNL⟩ := List.nodup_cons.mp hN
      have hBefore' (y : Mask) (hy : y ∈ L) (z : Mask) (hz : z ∈ x::A) : joinOne y z = true := by
        rcases List.mem_cons.mp hz with heq | hz
        · subst z
          exact hPair y (List.mem_cons_of_mem _ hy) x List.mem_cons_self (fun he => hNx (he ▸ hy))
        · exact hBefore y (List.mem_cons_of_mem _ hy) z hz
      obtain ⟨R,hR,hP⟩ := ih hNL (x::A) hBefore'
        (fun p hp q hq => hPair p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
      have hLegal : A.all (joinOne x) = true :=
        List.all_eq_true.mpr (fun z hz => hBefore x List.mem_cons_self z hz)
      refine ⟨R,?_,hP.trans List.perm_middle⟩
      simp only [List.length_cons,grow,hLegal,ite_true]
      exact List.mem_append_right _ hR

theorem cand8_nodup : cand8.Nodup := by decide +kernel
theorem pairSeed_nodup : pairSeed.Nodup := by decide +kernel
theorem cand8_misses_seed : ∀ t ∈ cand8, t ∉ pairSeed := by decide +kernel

theorem normalized_shape_rows {E : List Mask} (hN : E.Nodup) (hTr : ∀ t ∈ E, triple t)
    (hHi : ∀ t ∈ E, ∀ p, bit t p → 6 ≤ p.val)
    (hPair : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → joinOne x y = true)
    (hSeeds : pairSeed ⊆ E) :
    ∃ R ∈ grow cand8 (E.length-2) pairSeed, R.Perm E := by
  let L := cand8.filter (fun t => E.contains t)
  have hN' : L.Nodup := cand8_nodup.filter _
  have hLE : L ⊆ E := fun t ht => List.contains_iff_mem.mp (List.mem_filter.mp ht).2
  have hLC : L ⊆ cand8 := fun _ ht => (List.mem_filter.mp ht).1
  have hP : (L ++ pairSeed).Perm E := by
    have hN'' := no_dup_append_of_neq hN' pairSeed_nodup (fun a ha b hb heq => by
      subst b
      exact cand8_misses_seed a (hLC ha) hb)
    apply (List.perm_ext_iff_of_nodup hN'' hN).mpr
    intro t
    constructor
    · intro h
      exact (List.mem_append.mp h).elim (fun h => hLE h) (fun h => hSeeds h)
    · intro ht
      by_cases hS : t ∈ pairSeed
      · exact List.mem_append_right _ hS
      · apply List.mem_append_left
        apply List.mem_filter.mpr
        refine ⟨?_,List.contains_iff_mem.mpr ht⟩
        apply List.mem_filter.mpr
        refine ⟨raw8_contains (hTr t ht) (hHi t ht),List.all_eq_true.mpr ?_⟩
        intro a ha
        exact hPair t ht a (hSeeds ha) (fun h => hS (h.symm ▸ ha))
  have hlen := hP.length_eq
  rw [List.length_append] at hlen
  change L.length + 2 = E.length at hlen
  have hlen' : E.length-2 = L.length := by omega
  rw [hlen']
  obtain ⟨R,hR,hr⟩ := grow_complete (List.filter_sublist (l:=cand8)) hN' pairSeed
    (fun t ht s hs => hPair t (hLE ht) s (hSeeds hs) (fun h => cand8_misses_seed t (hLC ht) (h.symm ▸ hs)))
    (fun t ht s hs => hPair t (hLE ht) s (hLE hs))
  exact ⟨R,hR,hr.trans hP⟩

theorem normalized_five_six_pattern {E : List Mask} (hN : E.Nodup) (hTr : ∀ t ∈ E, triple t)
    (hHi : ∀ t ∈ E, ∀ p, bit t p → 6 ≤ p.val)
    (hPair : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → joinOne x y = true)
    (hSeeds : pairSeed ⊆ E) (hE : E.length = 5 ∨ E.length = 6) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      (E.Perm ((if E.length = 5 then base5 else base6).map (renameMask f))) ∧
      (∀ p : Label, p.val < 6 → f p = p) := by
  obtain ⟨R,hR,hP⟩ := normalized_shape_rows hN hTr hHi hPair hSeeds
  rcases hE with hE | hE <;> rw [hE] at hR ⊢
  · obtain ⟨f,hi,hs,ht,hf⟩ := five_row_iso hR
    exact ⟨f,hi,hs,hP.symm.trans ht,hf⟩
  · obtain ⟨f,hi,hs,ht,hf⟩ := six_row_iso hR
    exact ⟨f,hi,hs,hP.symm.trans ht,hf⟩

#print axioms normalized_five_six_pattern
end FanoMinus
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoMinus

theorem two_labels_of_length {L : List Label} (h : L.length=2) :
    ∃ p q, L=[p,q] := by
  cases L with
  | nil => simp at h
  | cons p L =>
      cases L with
      | nil => simp at h
      | cons q L =>
          have he : L.length=0 := by simp only [List.length_cons] at h; omega
          exact ⟨p,q,by rw [List.length_eq_zero_iff.mp he]⟩

theorem complement_len14 (L : List Label) (hN : L.Nodup) :
    L.length + ((List.finRange 14).filter (fun p => !L.contains p)).length = 14 := by
  let V := List.finRange 14
  have hP : (V.filter (fun p => L.contains p)).Perm L := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 14).filter _) hN).mpr
    intro p
    simp [List.mem_finRange]
  have hh := List.length_eq_countP_add_countP (fun p => L.contains p) (l:=V)
  have hv : V.length = 14 := List.length_finRange
  simp only [List.countP_eq_length_filter] at hh
  have hE : V.filter (fun p => decide (¬ L.contains p = true)) = V.filter (fun p => !L.contains p) := by
    apply List.filter_congr
    intro x _
    cases L.contains x <;> rfl
  rw [hP.length_eq,hE,hv] at hh
  exact hh.symm

theorem normalize_two_residue_edges {H : List Mask} {a b c d : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hn : ¬HasFour H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (hc : c ∈ residue H a b) (hd : d ∈ residue H a b) (hcd : c ≠ d) :
    ∃ f g : Label → Label, Function.Injective f ∧ Function.Injective g ∧
      (∀ p, f (g p) = p) ∧ (∀ p, g (f p) = p) ∧
      renameMask g a = 7 ∧ renameMask g b = 56 ∧
      renameMask g c = 448 ∧ renameMask g d = 1600 := by
  classical
  obtain ⟨hcH,hca,hcb⟩ := mem_residue.mp hc
  obtain ⟨hdH,hda,hdb⟩ := mem_residue.mp hd
  have hcda := residue_intersecting ha hb hab hn c hc d hd
  obtain ⟨p,hpc,hpd⟩ := common_label_of_not_disjoint (htr c hcH).1 hcda
  let A := support a
  let B := support b
  let C := (support c).erase p
  let D := (support d).erase p
  let W := p::(C ++ D)
  let K := A ++ B ++ W
  let Z := (List.finRange 14).filter (fun q => !K.contains q)
  let L := K ++ Z
  have hAN : A.Nodup := (List.nodup_finRange 14).filter _
  have hBN : B.Nodup := (List.nodup_finRange 14).filter _
  have hCN₀ : (support c).Nodup := (List.nodup_finRange 14).filter _
  have hDN₀ : (support d).Nodup := (List.nodup_finRange 14).filter _
  have hCN : C.Nodup := hCN₀.erase _
  have hDN : D.Nodup := hDN₀.erase _
  have hCa (q : Label) (hq : q ∈ C) : q ≠ p ∧ bit c q := by
    obtain ⟨h₁,h₂⟩ := hCN₀.mem_erase_iff.mp hq
    exact ⟨h₁,mem_support.mp h₂⟩
  have hDa (q : Label) (hq : q ∈ D) : q ≠ p ∧ bit d q := by
    obtain ⟨h₁,h₂⟩ := hDN₀.mem_erase_iff.mp hq
    exact ⟨h₁,mem_support.mp h₂⟩
  have hW (q : Label) (hq : q ∈ W) : bit c q ∨ bit d q := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl hpc
    rcases List.mem_append.mp hq with hq | hq
    · exact .inl (hCa q hq).2
    · exact .inr (hDa q hq).2
  have hWN : W.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,no_dup_append_of_neq hCN hDN ?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact (hCa p h).1 rfl
      · exact (hDa p h).1 rfl
    · intro x hx y hy heq
      subst y
      have he := hl c hcH d hdH hcd x p (hCa x hx).2 (hDa x hy).2 hpc hpd
      exact (hCa x hx).1 he
  have hAB : (A ++ B).Nodup := by
    apply no_dup_append_of_neq hAN hBN
    intro x hx y hy heq
    subst y
    exact no_common_of_disjoint (htr a ha).1 hab (mem_support.mp hx) (mem_support.mp hy)
  have hKN : K.Nodup := by
    apply no_dup_append_of_neq hAB hWN
    intro x hx y hy heq
    subst y
    rcases List.mem_append.mp hx with hA | hB
    · rcases hW x hy with hC | hD
      · exact no_common_of_disjoint (htr c hcH).1 (disjoint_symm hca) hC (mem_support.mp hA)
      · exact no_common_of_disjoint (htr d hdH).1 (disjoint_symm hda) hD (mem_support.mp hA)
    · rcases hW x hy with hC | hD
      · exact no_common_of_disjoint (htr c hcH).1 (disjoint_symm hcb) hC (mem_support.mp hB)
      · exact no_common_of_disjoint (htr d hdH).1 (disjoint_symm hdb) hD (mem_support.mp hB)
  have hLN : L.Nodup := by
    apply no_dup_append_of_neq hKN ((List.nodup_finRange 14).filter _)
    intro x hx y hy heq
    subst y
    exact Bool.not_eq.mp (List.mem_filter.mp hy).2 (List.contains_iff_mem.mpr hx)
  have hLen : L.length = 14 := by
    change (K ++ Z).length = 14
    rw [List.length_append]
    exact complement_len14 K hKN
  obtain ⟨f,hfi,hfs,hf⟩ := role_map_assoc hLen hLN
  let g := fun j => Classical.choose (hfs j)
  have hfg (j : Label) : f (g j) = j := Classical.choose_spec (hfs j)
  have hgf (i : Label) : g (f i) = i := hfi (hfg (f i))
  have hgi : Function.Injective g := fun i j he => (hfg i).symm.trans ((congrArg f he).trans (hfg j))
  obtain ⟨a0,a1,a2,hA⟩ := three_labels_of_length (htr a ha).2
  obtain ⟨b0,b1,b2,hB⟩ := three_labels_of_length (htr b hb).2
  have hCL : C.length = 2 := by
    unfold C
    rw [List.length_erase_of_mem (mem_support.mpr hpc),(htr c hcH).2]
  have hDL : D.length = 2 := by
    unfold D
    rw [List.length_erase_of_mem (mem_support.mpr hpd),(htr d hdH).2]
  obtain ⟨c0,c1,hC⟩ := two_labels_of_length hCL
  obtain ⟨d0,d1,hD⟩ := two_labels_of_length hDL
  have hL : L = [a0,a1,a2,b0,b1,b2,p,c0,c1,d0,d1] ++ Z := by
    change (support a ++ support b ++ (p::(C ++ D))) ++ Z = _
    rw [hA,hB,hC,hD]
    rfl
  have hpf (i : Label) (hi : i.val < 11) :
      f i = ([a0,a1,a2,b0,b1,b2,p,c0,c1,d0,d1] : List Label)[i.val]'hi := by
    rw [hf]
    have hEq := congrArg (fun l : List Label => l[i.val]?) hL
    rw [List.getElem?_eq_getElem (by rw [hLen]; exact i.isLt),List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi] at hEq
    exact Option.some.inj hEq
  have f0 : f 0 = a0 := hpf 0 (by decide)
  have f1 : f 1 = a1 := hpf 1 (by decide)
  have f2 : f 2 = a2 := hpf 2 (by decide)
  have f3 : f 3 = b0 := hpf 3 (by decide)
  have f4 : f 4 = b1 := hpf 4 (by decide)
  have f5 : f 5 = b2 := hpf 5 (by decide)
  have f6 : f 6 = p := hpf 6 (by decide)
  have f7 : f 7 = c0 := hpf 7 (by decide)
  have f8 : f 8 = c1 := hpf 8 (by decide)
  have f9 : f 9 = d0 := hpf 9 (by decide)
  have f10 : f 10 = d1 := hpf 10 (by decide)
  have hPc : (support c).Perm [p,c0,c1] := by
    have h' : (support c).Perm (p::C) := List.perm_cons_erase (mem_support.mpr hpc)
    rw [hC] at h'
    exact h'
  have hPd : (support d).Perm [p,d0,d1] := by
    have h' : (support d).Perm (p::D) := List.perm_cons_erase (mem_support.mpr hpd)
    rw [hD] at h'
    exact h'
  have hae : renameMask f 7 = a := by
    change renameMask f (encodeLabels [0,1,2]) = a
    rw [rename_encode]
    simpa only [List.map_cons,List.map_nil,f0,f1,f2] using (encode_of_support_perm (htr a ha).1 (List.Perm.of_eq hA)).symm
  have hbe : renameMask f 56 = b := by
    change renameMask f (encodeLabels [3,4,5]) = b
    rw [rename_encode]
    simpa only [List.map_cons,List.map_nil,f3,f4,f5] using (encode_of_support_perm (htr b hb).1 (List.Perm.of_eq hB)).symm
  have hce : renameMask f 448 = c := by
    change renameMask f (encodeLabels [6,7,8]) = c
    rw [rename_encode]
    simpa only [List.map_cons,List.map_nil,f6,f7,f8] using (encode_of_support_perm (htr c hcH).1 hPc).symm
  have hde : renameMask f 1600 = d := by
    change renameMask f (encodeLabels [6,9,10]) = d
    rw [rename_encode]
    simpa only [List.map_cons,List.map_nil,f6,f9,f10] using (encode_of_support_perm (htr d hdH).1 hPd).symm
  refine ⟨f,g,hfi,hgi,hfg,hgf,?_,?_,?_,?_⟩
  · rw [← hae,rename_left_inverse hfi hgi hgf (by decide)]
  · rw [← hbe,rename_left_inverse hfi hgi hgf (by decide)]
  · rw [← hce,rename_left_inverse hfi hgi hgf (by decide)]
  · rw [← hde,rename_left_inverse hfi hgi hgf (by decide)]

#print axioms normalize_two_residue_edges
end FanoMinus
end ShanDenseSemantics


namespace ShanDenseSemantics
namespace FanoMinus

theorem low_labels_in_anchors : ∀ p : Label, p.val < 6 → bit 7 p ∨ bit 56 p := by unfold bit; decide +kernel

theorem rename_compose_labels (f g : Label → Label) (t : Mask) :
    renameMask f (renameMask g t) = renameMask (fun p => f (g p)) t := by
  change renameMask f (encodeLabels ((support t).map g)) = _
  rw [rename_encode,List.map_map]
  rfl

theorem actual_five_six_fano_minus {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hn : ¬HasFour H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (hr : (residue H a b).length = 5 ∨ (residue H a b).length = 6) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      renameMask f 7 = a ∧ renameMask f 56 = b ∧
      (residue H a b).Perm ((if (residue H a b).length = 5 then base5 else base6).map (renameMask f)) := by
  let R := residue H a b
  have hRN : R.Nodup := hN.filter _
  have hBig : 2 ≤ R.length := by
    change R.length = 5 ∨ R.length = 6 at hr
    omega
  have hCD : ∃ c d, c ∈ R ∧ d ∈ R ∧ c ≠ d := by
    cases hL : R with
    | nil => rw [hL] at hBig; contradiction
    | cons c L =>
        cases L with
        | nil => rw [hL] at hBig; contradiction
        | cons d L =>
            have hh : (c::d::L).Nodup := hL ▸ hRN
            refine ⟨c,d,by simp,by simp,?_⟩
            intro e
            exact (List.nodup_cons.mp hh).1 (by simp [e])
  obtain ⟨c,d,hc,hd,hcd⟩ := hCD
  obtain ⟨f,g,hfi,hgi,hfg,hgf,hA,hB,hC,hD⟩ := normalize_two_residue_edges htr hl hn ha hb hab hc hd hcd
  let E := R.map (renameMask g)
  have hTrR : ∀ t ∈ R, triple t := fun t ht => htr t (mem_residue.mp ht).1
  have hETr (t : Mask) (ht : t ∈ E) : triple t := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hgi (hTrR s hs)
  have hEN : E.Nodup := rename_nodup hgi (fun t ht => (hTrR t ht).1) hRN
  have hSeeds : pairSeed ⊆ E := by
    intro t ht
    simp only [pairSeed,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact List.mem_map.mpr ⟨c,hc,hC⟩
    · exact List.mem_map.mpr ⟨d,hd,hD⟩
  have hHi (t : Mask) (ht : t ∈ E) (p : Label) (hp : bit t p) : 6 ≤ p.val := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    by_cases hlp : p.val < 6
    · obtain ⟨hsH,hsA,hsB⟩ := mem_residue.mp hs
      have hA' := (rename_disjoint_iff hgi (htr s hsH).1).mpr (disjoint_symm hsA)
      have hB' := (rename_disjoint_iff hgi (htr s hsH).1).mpr (disjoint_symm hsB)
      rw [hA] at hA'
      rw [hB] at hB'
      rcases low_labels_in_anchors p hlp with h | h
      · exact False.elim (no_common_of_disjoint (rename_lt g s) hA' hp h)
      · exact False.elim (no_common_of_disjoint (rename_lt g s) hB' hp h)
    · exact Nat.le_of_not_gt hlp
  have hJ (x : Mask) (hx : x ∈ E) (y : Mask) (hy : y ∈ E) (hne : x ≠ y) :
      joinOne x y = true := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have hU := hTrR u hu
    have huv : u ≠ v := fun h => hne (h ▸ rfl)
    have hLin := hl u (mem_residue.mp hu).1 v (mem_residue.mp hv).1 huv
    have hm := residue_intersecting ha hb hab hn u hu v hv
    exact joinOne_of_linear_hit (rename_triple hgi hU) (rename_oneCommon hgi hLin)
      (fun hd => hm ((rename_disjoint_iff hgi hU.1).mp hd))
  have hE : E.length = 5 ∨ E.length = 6 := by simpa only [E,List.length_map] using hr
  obtain ⟨k,hki,hks,hNorm,hFix⟩ := normalized_five_six_pattern hEN hETr hHi hJ hSeeds hE
  let f' := fun p => f (k p)
  have hLen : E.length = R.length := List.length_map (renameMask g)
  let Base := if R.length = 5 then base5 else base6
  have hNorm' : E.Perm (Base.map (renameMask k)) := by
    rw [hLen] at hNorm
    exact hNorm
  have hRecover : E.map (renameMask f) = R := by
    dsimp [E]
    rw [List.map_map]
    calc
      _ = R.map id := List.map_congr_left (fun t ht => rename_left_inverse hgi hfi hfg (hTrR t ht).1)
      _ = R := List.map_id R
  have hp := hNorm'.map (renameMask f)
  rw [hRecover,List.map_map] at hp
  have hMap : Base.map (fun t => renameMask f (renameMask k t)) = Base.map (renameMask f') :=
    List.map_congr_left (fun t _ => rename_compose_labels f k t)
  change R.Perm (Base.map (fun t => renameMask f (renameMask k t))) at hp
  rw [hMap] at hp
  have hfa : renameMask f (7 : Mask) = a := hA ▸ rename_left_inverse hgi hfi hfg (htr a ha).1
  have hfb : renameMask f (56 : Mask) = b := hB ▸ rename_left_inverse hgi hfi hfg (htr b hb).1
  have hF7 : renameMask f' 7 = renameMask f 7 := by
    change renameMask f' (encodeLabels [0,1,2]) = renameMask f (encodeLabels [0,1,2])
    rw [rename_encode,rename_encode]
    have hh (p : Label) (h : p.val < 6) : f' p = f p := by unfold f'; rw [hFix p h]
    simp only [List.map_cons,List.map_nil,hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)]
  have hF56 : renameMask f' 56 = renameMask f 56 := by
    change renameMask f' (encodeLabels [3,4,5]) = renameMask f (encodeLabels [3,4,5])
    rw [rename_encode,rename_encode]
    have hh (p : Label) (h : p.val < 6) : f' p = f p := by unfold f'; rw [hFix p h]
    simp only [List.map_cons,List.map_nil,hh 3 (by decide),hh 4 (by decide),hh 5 (by decide)]
  have hFsur : Function.Surjective f := fun p => ⟨g p,hfg p⟩
  exact ⟨f',hfi.comp hki,hFsur.comp hks,hF7.trans hfa,hF56.trans hfb,hp⟩

#print axioms actual_five_six_fano_minus
end FanoMinus
end ShanDenseSemantics
