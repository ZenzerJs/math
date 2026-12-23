import ShanDenseFourResidueShapes


namespace ShanDenseSemantics

open ShanDenseSearch (Slot chooseTwo slotFamily sCount run seedOK Fits pCount)

def paschA : List Nat := List.range 8
def paschF : List Nat := (List.range 6).map (· + 8)
def paschAnchors : List Mask := [7,56]
def paschFixed : List Mask := [1792,6400,10752,13312]

theorem mem_paschA {i : Nat} : i ∈ paschA ↔ i < 8 := by simp [paschA]
theorem mem_paschF {i : Nat} : i ∈ paschF ↔ 8 ≤ i ∧ i < 14 := by
  simp only [paschF,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨i-8,by omega,by omega⟩

theorem mixedFits_partition {seed H E U V : List Mask}
    (hcover : ∀ i < 14, i ∈ U ∨ i ∈ V)
    (hU : ∀ i ∈ U, i < 14) (hV : ∀ i ∈ V, i < 14) (hsep : ∀ i ∈ U, i ∉ V)
    (hn : E.Nodup) (hsub : E ⊆ H)
    (hseed : seed ⊆ H) (hnotSeed : ∀ t ∈ E, t ∉ seed)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ U) → t ∈ seed)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ V) → t ∈ seed) :
    ∃ Z, ShanDenseSearch.Fits (slotFamily seed U V) Z ∧ (Z.map Prod.snd).Perm E ∧
      ∀ b : Bool, pCount Z b (fun _ => true) = E.countP (fun t => hasTwoOn V t == b) := by
  have hcov : ∀ t ∈ E, ∃ s ∈ slotFamily seed U V, t ∈ s.2 := by
    intro t ht
    have htH := hsub ht
    exact mixed_slot_coverage hcover hseed hlin htH (htr t htH) (hnotSeed t ht)
      (hPureA t htH) (hPureF t htH)
  have hunq : ∀ s ∈ slotFamily seed U V,
      ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one hU hV hlin hs (hsub hx) (hsub hy) hxs hys
  obtain ⟨Z,hFit,hPerm⟩ := ShanDenseSearch.exists_fits_perm_of_coverage hn hcov hunq
  refine ⟨Z,hFit,hPerm,?_⟩
  intro b
  rw [hFit.pCount_tag (hasTwoOn V) (slot_tag_hasTwoOn hsep) b, hPerm.countP_eq]

theorem mask_bound_from_side {t : Mask} {k : Nat} (ht : t < 2^14)
    (hside : ∀ i : Label, bit t i → i.val < k) : t < 2^k := by
  by_cases hh : t < 2^k
  · exact hh
  exfalso
  obtain ⟨i,hi,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_gt hh)
  have hi14 : i < 14 := by
    by_cases ho : i < 14
    · exact ho
    · have hp : t < 2^i := Nat.lt_of_lt_of_le ht
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
      have hFalse := Nat.testBit_lt_two_pow hp
      simp [hFalse] at hbit
  have hlt := hside ⟨i,hi14⟩ hbit
  change i < k at hlt
  omega

private theorem anchor_paschA_bits :
    ∀ i : Label, ((7 : Mask).testBit i.val = true ∨ (56 : Mask).testBit i.val = true) →
      i.val < 8 := by decide +kernel

private theorem fixed_pasch_in_residue :
    paschFixed.all (fun t => disjointB 7 t && disjointB 56 t) = true := by decide +kernel

theorem only_fixed_on_PaschF {H : List Mask} (hseed : basePasch ⊆ H)
    (hcap : RemainderBound 4 H) {t : Mask} (htH : t ∈ H)
    (hF : ∀ i : Label, bit t i → i.val ∈ paschF) : t ∈ paschFixed := by
  have h7 : (7 : Mask) ∈ H := hseed (by decide)
  have h56 : (56 : Mask) ∈ H := hseed (by decide)
  have d1 : disjoint 7 t := (disjoint_labels_iff (by decide)).mpr (fun i hi =>
    (Nat.not_le_of_lt (anchor_paschA_bits i (.inl hi.1))) (mem_paschF.mp (hF i hi.2)).1)
  have d2 : disjoint 56 t := (disjoint_labels_iff (by decide)).mpr (fun i hi =>
    (Nat.not_le_of_lt (anchor_paschA_bits i (.inr hi.1))) (mem_paschF.mp (hF i hi.2)).1)
  have htR := mem_residue.mpr ⟨htH,d1,d2⟩
  have hBound := hcap 7 h7 56 h56 (by rfl)
  by_cases htS : t ∈ paschFixed
  · exact htS
  exfalso
  have hn : (t :: paschFixed).Nodup := List.nodup_cons.mpr ⟨htS,by decide⟩
  have hsub : t :: paschFixed ⊆ residue H 7 56 := by
    intro e he
    rcases List.mem_cons.mp he with hh | hh
    · exact hh.symm ▸ htR
    · have hbb := List.all_eq_true.mp fixed_pasch_in_residue e hh
      rcases Bool.and_eq_true_iff.mp hbb with ⟨h1,h2⟩
      exact mem_residue.mpr ⟨hseed (List.mem_append_right paschAnchors hh),
        disjointB_eq_true.mp h1,disjointB_eq_true.mp h2⟩
  have hLen := hn.length_le_of_subset hsub
  change 5 ≤ (residue H 7 56).length at hLen
  omega

def paschPureADomain : List Mask :=
  (List.range 256).filter (fun t =>
    ((support t).length == 3) && t != 7 && t != 56 && linearPairB t 7 && linearPairB t 56)

set_option maxHeartbeats 0 in
theorem paschPureADomain_size : paschPureADomain.length = 24 := by decide +kernel

theorem pureA_in_Pasch_domain {t : Mask} (ht : triple t)
    (hA : ∀ i : Label, bit t i → i.val ∈ paschA)
    (h7 : t ≠ 7) (h56 : t ≠ 56) (hlin7 : oneCommon t 7) (hlin56 : oneCommon t 56) :
    t ∈ paschPureADomain := by
  have hb := mask_bound_from_side (k:=8) ht.1 (fun i hi => mem_paschA.mp (hA i hi))
  have hlin7' := (linearPairB_eq_true ht.1).mpr hlin7
  have hlin56' := (linearPairB_eq_true ht.1).mpr hlin56
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, by
    simp [ht.2,h7,h56,hlin7',hlin56']⟩

def paschPartialSeed (D : List Mask) : List Mask := (paschAnchors ++ D) ++ paschFixed

def paschSlots (D : List Mask) : List Slot := slotFamily (paschPartialSeed D) paschA paschF

def paschRow (D : List Mask) (w v : Nat) : Bool :=
  seedOK 4 (paschPartialSeed D) && run 4 (paschPartialSeed D) (paschSlots D) w v

theorem paschRow_of_fits {D : List Mask} {w v : Nat}
    {H : List Mask} {Z : List (Bool × Mask)} (coh : ShanDenseSearch.Coherent 4 H)
    (hfit : Fits (paschSlots D) Z)
    (hM : ∀ e ∈ paschPartialSeed D ++ Z.map Prod.snd, e ∈ H)
    (hN : (paschPartialSeed D ++ Z.map Prod.snd).Nodup)
    (hD : ShanDenseSearch.minDegree (paschPartialSeed D ++ Z.map Prod.snd) = true)
    (hF : pCount Z true (fun _ => true) = w)
    (hA : pCount Z false (fun _ => true) = v) : paschRow D w v = true := by
  have hSeed : ∀ t ∈ paschPartialSeed D, t ∈ H := fun t ht => hM t (List.mem_append_left _ ht)
  have hn := (List.nodup_append.mp hN).1
  have hRun := ShanDenseSearch.run_of_fits coh hfit hM hN hD
  rw [hF,hA] at hRun
  exact Bool.and_eq_true_iff.mpr ⟨ShanDenseSearch.seedOK_of_coherent coh hSeed hn,hRun⟩

#print axioms mixedFits_partition
#print axioms only_fixed_on_PaschF
#print axioms paschPureADomain_size
#print axioms paschRow_of_fits
end ShanDenseSemantics


namespace ShanDenseSemantics
open ShanDenseSearch (slotFamily sCount)

private def paschAKeys := ShanDenseSearch.chooseTwo paschA
private def paschFKeys := ShanDenseSearch.chooseTwo paschF

private theorem count_slotFamily_F {seed U V : List Mask} (hU : U.isEmpty = false) :
    sCount (slotFamily seed U V) true (fun _ => true) =
      ((ShanDenseSearch.chooseTwo V).filter (fun t => seed.all (linearPairB t))).length := by
  simp [sCount, slotFamily, List.countP_map, List.countP_append, Function.comp_def,
    ShanDenseSearch.any_const_true, hU] <;> rfl

private theorem count_slotFamily_A {seed U V : List Mask} (hV : V.isEmpty = false) :
    sCount (slotFamily seed U V) false (fun _ => true) =
      ((ShanDenseSearch.chooseTwo U).filter (fun t => seed.all (linearPairB t))).length := by
  simp [sCount, slotFamily, List.countP_map, List.countP_append, Function.comp_def,
    ShanDenseSearch.any_const_true, hV] <;> rfl

set_option maxHeartbeats 0 in
private theorem paschFKeys_compatible_low : ∀ e : Fin 256,
    paschFKeys.all (fun p => linearPairB p e.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem paschAKeys_compatible_fixed :
    paschAKeys.all (fun p => paschFixed.all (linearPairB p)) = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem paschAKeys_cover3 :
    ∀ e : Fin 256, (support e.val).length = 3 →
      (paschAKeys.filter (fun p => !(linearPairB p e.val))).length = 3 := by decide +kernel

private theorem paschAKeys_len : paschAKeys.length = 28 := by decide +kernel

private theorem paschFKeys_free :
    (paschFKeys.filter (fun p => paschFixed.all (linearPairB p))).length = 3 := by decide +kernel

private theorem linearPair_of_missing {i j : Nat} (hi : i < 14) (hj : j < 14) {e : Mask}
    (h : ¬bit e ⟨i,hi⟩) : linearPairB (pairMask i j) e = true := by
  apply (linearPairB_eq_true (pairMask_lt hi hj)).mpr
  have one (x : Label) (hx : bit (pairMask i j) x) (he : bit e x) : x = ⟨j,hj⟩ := by
    rcases (bit_or _ _ _).mp hx with hxi | hxj
    · exact False.elim (h ((Fin.ext ((bit_vertex i x).mp hxi).symm : x = ⟨i,hi⟩) ▸ he))
    · exact Fin.ext ((bit_vertex j x).mp hxj).symm
  intro x y hx hxe hy hye
  exact (one x hx hxe).trans (one y hy hye).symm

private theorem fail_linearPair_yields_bits {i j : Nat} (hi : i < 14) (hj : j < 14) {e : Mask}
    (h : linearPairB (pairMask i j) e = false) : bit e ⟨i,hi⟩ ∧ bit e ⟨j,hj⟩ := by
  classical
  constructor
  · by_cases he : bit e ⟨i,hi⟩
    · exact he
    · have hx := linearPair_of_missing (j:=j) hi hj he
      rw [h] at hx
      contradiction
  · by_cases he : bit e ⟨j,hj⟩
    · exact he
    · have hx := linearPair_of_missing (j:=i) hj hi he
      rw [show pairMask j i = pairMask i j by simp [pairMask, Nat.or_comm],h] at hx
      contradiction

private theorem key_not_used_twice {p e f : Mask}
    (hp : p ∈ paschAKeys) (he : linearPairB p e = false) (hf : linearPairB p f = false)
    (hl : oneCommon e f) : False := by
  obtain ⟨i,hi,j,hj,hilt,rfl⟩ := chooseTwo_pair_of_mem hp
  have hi14 : i < 14 := Nat.lt_trans (mem_paschA.mp hi) (by decide)
  have hj14 : j < 14 := Nat.lt_trans (mem_paschA.mp hj) (by decide)
  obtain ⟨hei,hej⟩ := fail_linearPair_yields_bits hi14 hj14 he
  obtain ⟨hfi,hfj⟩ := fail_linearPair_yields_bits hi14 hj14 hf
  have h := congrArg Fin.val (hl _ _ hei hfi hej hfj)
  change i = j at h
  omega

private def availableA (L : List Mask) : List Mask :=
  paschAKeys.filter (fun p => L.all (linearPairB p))

theorem paschA_pair_budget {L : List Mask} (hN : L.Nodup)
    (hB : ∀ t ∈ L, t < 256 ∧ (support t).length = 3) (hL : Linear L) :
    (availableA L).length + 3*L.length = 28 := by
  induction L with
  | nil =>
      change (paschAKeys.filter (fun _ => true)).length = 28
      rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
      exact paschAKeys_len
  | cons e ee ih =>
      rcases List.nodup_cons.mp hN with ⟨hne,hNd⟩
      have ih' := ih hNd (fun f hf => hB f (List.mem_cons_of_mem _ hf))
        (fun x hx y hy hh => hL x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hh)
      have headB := hB e (by simp)
      have h3 := paschAKeys_cover3 ⟨e,headB.1⟩ headB.2
      change (paschAKeys.filter (fun p => !(linearPairB p e))).length = 3 at h3
      have hD : (availableA ee).filter (fun p => !(linearPairB p e)) =
          paschAKeys.filter (fun p => !(linearPairB p e)) := by
        rw [availableA, List.filter_filter]
        apply List.filter_congr
        intro p hp
        cases he : linearPairB p e
        · have ht : ee.all (linearPairB p) = true := by
            apply List.all_eq_true.mpr
            intro f hf
            cases hq : linearPairB p f
            · exact False.elim (key_not_used_twice hp he hq
                (hL e (by simp) f (by simp [hf]) (fun h => hne (h.symm ▸ hf))))
            · rfl
          simp [ht]
        · simp
      have hGood : (availableA ee).filter (fun p => linearPairB p e) = availableA (e::ee) := by
        simp [availableA, List.filter_filter]
      have hSum := bool_count_partition (availableA ee) (fun p => linearPairB p e)
      simp only [List.countP_eq_length_filter] at hSum
      have hSum' :
          ((availableA ee).filter (fun p => linearPairB p e)).length +
          ((availableA ee).filter (fun p => !(linearPairB p e))).length =
          (availableA ee).length := by simpa using hSum
      rw [hGood,hD,h3] at hSum'
      simp only [List.length_cons]
      omega

theorem pasch_slot_counts {D : List Mask} (hLow : ∀ t ∈ paschAnchors ++ D, t < 256) :
    sCount (paschSlots D) true (fun _ => true) = 3 ∧
    sCount (paschSlots D) false (fun _ => true) = (availableA (paschAnchors ++ D)).length := by
  change sCount (slotFamily (paschPartialSeed D) paschA paschF) true (fun _ => true) = 3 ∧
    sCount (slotFamily (paschPartialSeed D) paschA paschF) false (fun _ => true) =
      (availableA (paschAnchors ++ D)).length
  rw [count_slotFamily_F (by decide),count_slotFamily_A (by decide)]
  constructor
  · change (paschFKeys.filter (fun p => (paschPartialSeed D).all (linearPairB p))).length = 3
    rw [← paschFKeys_free]
    congr 1
    apply List.filter_congr
    intro p hp
    have hAll : (paschAnchors ++ D).all (linearPairB p) = true := by
      apply List.all_eq_true.mpr
      intro t ht
      exact List.all_eq_true.mp (paschFKeys_compatible_low ⟨t,hLow t ht⟩) p hp
    unfold paschPartialSeed
    rw [List.all_append,hAll]
    rfl
  · change (paschAKeys.filter (fun p => (paschPartialSeed D).all (linearPairB p))).length =
      (availableA (paschAnchors ++ D)).length
    unfold availableA
    congr 1
    apply List.filter_congr
    intro p hp
    have hAll := List.all_eq_true.mp paschAKeys_compatible_fixed p hp
    unfold paschPartialSeed
    rw [List.all_append,hAll]
    simp

#print axioms paschA_pair_budget
#print axioms pasch_slot_counts
end ShanDenseSemantics


namespace ShanDenseSemantics

private def lowPaschBit (t : Mask) : Bool := (support t).all (fun i => decide (i.val < 8))

private theorem lowPaschBit_iff (t : Mask) :
    lowPaschBit t = true ↔ ∀ i : Label, bit t i → i.val ∈ paschA := by
  simp [lowPaschBit,mem_support,mem_paschA]

theorem literal_pasch_feasible_row {H : List Mask} (hm : 24 ≤ H.length)
    (hbase : basePasch ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) :
    ∃ (D : List Mask) (w v : Nat), D.Sublist paschPureADomain ∧ D.Nodup ∧ Linear D ∧
      D.length ≤ 3 ∧ w ≤ 3 ∧ v + 3*(D.length+2) ≤ 28 ∧
      H.length = D.length + 6 + w + v ∧ paschRow D w v = true := by
  let D := paschPureADomain.filter (fun t => H.contains t)
  have hDinfo (t : Mask) : t ∈ D ↔ t ∈ H ∧
      (∀ i : Label, bit t i → i.val ∈ paschA) ∧ t ≠ 7 ∧ t ≠ 56 := by
    constructor
    · intro ht
      obtain ⟨hDom,hH⟩ := List.mem_filter.mp ht
      obtain ⟨hLo,hValid⟩ := List.mem_filter.mp hDom
      have hB : t < 256 := List.mem_range.mp hLo
      have h7 : t ≠ 7 := by
        intro h
        subst t
        simp at hValid
      have h56 : t ≠ 56 := by
        intro h
        subst t
        simp at hValid
      refine ⟨List.contains_iff_mem.mp hH,?_,h7,h56⟩
      intro i hbit
      apply mem_paschA.mpr
      by_cases h : i.val < 8
      · exact h
      · have hp : t < 2^i.val :=
          Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (n:=2) (i:=8) (j:=i.val)
            (by decide) (Nat.le_of_not_gt h))
        have h0 := Nat.testBit_lt_two_pow hp
        change t.testBit i.val = true at hbit
        simp [h0] at hbit
    · rintro ⟨hH,hA,h7,h56⟩
      apply List.mem_filter.mpr
      exact ⟨pureA_in_Pasch_domain (htr t hH) hA h7 h56
        (hlin t hH 7 (hbase (by decide)) h7) (hlin t hH 56 (hbase (by decide)) h56),
        List.contains_iff_mem.mpr hH⟩
  have hDsub : D.Sublist paschPureADomain := List.filter_sublist
  have hDN : D.Nodup := (show paschPureADomain.Nodup from by decide +kernel).filter _
  have hDlin : Linear D := fun x hx y hy hne =>
    hlin x ((hDinfo x).mp hx).1 y ((hDinfo y).mp hy).1 hne
  let low := paschAnchors ++ D
  let seed := paschPartialSeed D
  have hLowH : low ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact hbase (List.mem_append_left paschFixed hh)
    · exact ((hDinfo t).mp hh).1
  have hLowB : ∀ t ∈ low, t < 256 ∧ (support t).length = 3 := by
    intro t ht
    have hTriple := htr t (hLowH ht)
    refine ⟨?_,hTriple.2⟩
    rcases List.mem_append.mp ht with hh | hh
    · simp [paschAnchors] at hh
      rcases hh with rfl | rfl <;> decide
    · exact mask_bound_from_side (k:=8) hTriple.1
        (fun i hi => mem_paschA.mp (((hDinfo t).mp hh).2.1 i hi))
  have hLowN : low.Nodup := by
    apply no_dup_append_of_neq (show paschAnchors.Nodup from by decide) hDN
    intro x hx y hy he
    subst y
    obtain ⟨_,_,hx7,hx56⟩ := (hDinfo x).mp hy
    simp [paschAnchors] at hx
    exact hx.elim hx7 hx56
  have hSeedH : seed ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact hLowH hh
    · exact hbase (List.mem_append_right paschAnchors hh)
  have hSeedN : seed.Nodup := by
    apply no_dup_append_of_neq hLowN (show paschFixed.Nodup from by decide)
    intro x hx y hy he
    subst y
    have hxB := (hLowB x hx).1
    simp [paschFixed] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact (show ¬ ((1792 : Nat) < 256) by decide) hxB
    · exact (show ¬ ((6400 : Nat) < 256) by decide) hxB
    · exact (show ¬ ((10752 : Nat) < 256) by decide) hxB
    · exact (show ¬ ((13312 : Nat) < 256) by decide) hxB
  have hPureA : ∀ t ∈ H, (∀ i : Label, bit t i → i.val ∈ paschA) → t ∈ seed := by
    intro t ht htA
    by_cases he : t = 7 ∨ t = 56
    · have htAnc : t ∈ paschAnchors := by simpa [paschAnchors] using he
      exact List.mem_append_left _ (List.mem_append_left _ htAnc)
    · have htD := (hDinfo t).mpr ⟨ht,htA,fun h => he (.inl h),fun h => he (.inr h)⟩
      exact List.mem_append_left _ (List.mem_append_right _ htD)
  have hPureF : ∀ t ∈ H, (∀ i : Label, bit t i → i.val ∈ paschF) → t ∈ seed := by
    intro t ht htF
    exact List.mem_append_right _ (only_fixed_on_PaschF hbase hcap ht htF)
  let E := H.filter (fun t => !seed.contains t)
  have hEinfo (t : Mask) : t ∈ E ↔ t ∈ H ∧ t ∉ seed := by simp [E]
  have hEperm : (seed ++ E).Perm H := by
    apply (List.perm_ext_iff_of_nodup _ hn).mpr
    · intro t
      constructor
      · intro ht
        rcases List.mem_append.mp ht with he | he
        · exact hSeedH he
        · exact ((hEinfo t).mp he).1
      · intro ht
        by_cases hs : t ∈ seed
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ ((hEinfo t).mpr ⟨ht,hs⟩)
    · apply no_dup_append_of_neq hSeedN (hn.filter _)
      intro a ha b hb hh
      subst b
      exact ((hEinfo a).mp hb).2 ha
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i hA hF =>
    Nat.not_le_of_lt (mem_paschA.mp hA) (mem_paschF.mp hF).1
  obtain ⟨Z,hFits,hZ,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide)) (fun i h => (mem_paschF.mp h).2)
    hSep (hn.filter _) (fun t ht => ((hEinfo t).mp ht).1)
    hSeedH (fun t ht => ((hEinfo t).mp ht).2) htr hlin hPureA hPureF
  have hFit : ShanDenseSearch.Fits (paschSlots D) Z := hFits
  let w := E.countP (fun t => hasTwoOn paschF t == true)
  let v := E.countP (fun t => hasTwoOn paschF t == false)
  have hw := ShanDenseSearch.fits_count hFit true (fun _ => true)
  have hv := ShanDenseSearch.fits_count hFit false (fun _ => true)
  rcases pasch_slot_counts (D := D) (fun t ht => (hLowB t ht).1) with ⟨hwCap,hvCap⟩
  rw [hCounts true,hwCap] at hw
  rw [hCounts false,hvCap] at hv
  change w ≤ 3 at hw
  change v ≤ (availableA low).length at hv
  have hpBudget : (availableA low).length + 3*low.length = 28 :=
    paschA_pair_budget hLowN hLowB
      (fun t ht q hq hne => hlin t (hLowH ht) q (hLowH hq) hne)
  have huLen : low.length = D.length+2 := by simp [low,paschAnchors]
  rw [huLen] at hpBudget
  have hSeedLen : seed.length = D.length+6 := by
    change (low ++ paschFixed).length = D.length+6
    rw [List.length_append,huLen]
    rfl
  have hLen := hEperm.length_eq
  rw [List.length_append,hSeedLen] at hLen
  have hPart := bool_count_partition E (hasTwoOn paschF)
  change w+v = E.length at hPart
  refine ⟨D,w,v,hDsub,hDN,hDlin,by omega,hw,by omega,by omega,?_⟩
  have hPerm : (seed ++ Z.map Prod.snd).Perm H := (hZ.append_left seed).trans hEperm
  have hDeg : ShanDenseSearch.minDegree (seed ++ Z.map Prod.snd) = true := by
    rw [ShanDenseSearch.minDegree_perm hPerm]
    exact (search_minDegree_iff H).mpr hdeg
  exact paschRow_of_fits (coherent_of_semantics htr hlin hno hcap) hFit
    (fun e he => hPerm.mem_iff.mp he) (hPerm.symm.nodup hn) hDeg (hCounts true) (hCounts false)

def PaschRowsChecked : Prop :=
  ∀ (D : List Mask) (w v : Nat), D.Sublist paschPureADomain → D.Nodup → Linear D →
    D.length ≤ 3 → w ≤ 3 → v+3*(D.length+2) ≤ 28 →
    (D.length+6+w+v = 24 ∨ D.length+6+w+v = 25) → paschRow D w v = false

theorem exclude_literal_paschFour_if_rows {H : List Mask} (rows : PaschRowsChecked)
    (hm : H.length = 24 ∨ H.length = 25) (hbase : basePasch ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) : False := by
  have hm' : 24 ≤ H.length := by rcases hm with h | h <;> omega
  obtain ⟨D,w,v,hD,hdn,hdl,hd,hw,hbudget,hEq,hrow⟩ :=
    literal_pasch_feasible_row hm' hbase hn htr hlin hno hcap hdeg
  rw [hEq] at hm
  rw [rows D w v hD hdn hdl hd hw hbudget hm] at hrow
  contradiction

private theorem basePasch_all_bounded : basePasch.all (fun t => decide (t < 2^14)) = true := by
  decide +kernel

theorem exclude_relabelled_paschFour_if_rows {H : List Mask} (rows : PaschRowsChecked)
    (hm : H.length = 24 ∨ H.length = 25) (hpattern : PaschFourPattern H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) : False := by
  classical
  obtain ⟨f,hf,hs,hsub⟩ := hpattern
  let g (i : Label) := Classical.choose (hs i)
  have hfg (i : Label) : f (g i) = i := Classical.choose_spec (hs i)
  have hgf (i : Label) : g (f i) = i := hf (hfg (f i))
  have hg : Function.Injective g := by
    intro a b h
    exact (hfg a).symm.trans ((congrArg f h).trans (hfg b))
  have hgs : Function.Surjective g := fun i => ⟨f i,hgf i⟩
  let K := H.map (renameMask g)
  have hK : basePasch ⊆ K := by
    intro t ht
    have hb : t < 2^14 := of_decide_eq_true (List.all_eq_true.mp basePasch_all_bounded t ht)
    exact List.mem_map.mpr ⟨renameMask f t,hsub t ht,rename_left_inverse hf hg hgf hb⟩
  have hm' : K.length = 24 ∨ K.length = 25 := by simpa [K] using hm
  have htr' : ∀ t ∈ K, triple t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hg (htr q hq)
  exact exclude_literal_paschFour_if_rows rows hm' hK
    (rename_nodup hg (fun t ht => (htr t ht).1) hn) htr'
    (rename_linear hg hlin) (rename_noFour hg (fun t ht => (htr t ht).1) hno)
    (rename_remainderBound hg (fun t ht => (htr t ht).1) hcap)
    (rename_minDegree hg hgs hdeg)

theorem exclude_exact_four_if_rows {H : List Mask} {a b : Mask}
    (fr : FanoRowsChecked) (pr : PaschRowsChecked)
    (hm : H.length = 24 ∨ H.length = 25) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) (h4 : (residue H a b).length = 4) : False := by
  rcases exact_four_residue_shapes htr hlin hn hno ha hb hab h4 with hf | hp
  · exact exclude_relabelled_fanoFour_if_rows fr hm hf hn htr hlin hno hcap hdeg
  · exact exclude_relabelled_paschFour_if_rows pr hm hp hn htr hlin hno hcap hdeg

#print axioms literal_pasch_feasible_row
#print axioms exclude_relabelled_paschFour_if_rows
#print axioms exclude_exact_four_if_rows
end ShanDenseSemantics

namespace ShanDenseSemantics

def paschDegreeProfiles (m : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 4).map (· + 2)).flatMap fun u =>
    (List.range 4).filterMap fun w =>
      let v := m - 4 - u - w
      if m = 4+u+w+v ∧ 3*u+v ≤ 28 then some (u,w,v) else none

theorem paschDegreeProfiles_m24 : (paschDegreeProfiles 24).length = 14 := by decide +kernel
theorem paschDegreeProfiles_m25 : (paschDegreeProfiles 25).length = 12 := by decide +kernel

#print axioms paschDegreeProfiles_m24
#print axioms paschDegreeProfiles_m25
end ShanDenseSemantics

namespace ShanDenseSemantics
theorem paschDegreeProfiles_complete {m u w v : Nat} (hu₁ : 2 ≤ u) (hu₂ : u ≤ 5)
    (hw : w ≤ 3) (hm : m = 4+u+w+v) (hbudget : 3*u+v ≤ 28) :
    (u,w,v) ∈ paschDegreeProfiles m := by
  unfold paschDegreeProfiles
  apply List.mem_flatMap.mpr
  refine ⟨u,List.mem_map.mpr ⟨u-2,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨w,List.mem_range.mpr (by omega),?_⟩
  have hV : m-4-u-w=v := by omega
  change (if m = 4+u+w+(m-4-u-w) ∧ 3*u+(m-4-u-w) ≤ 28
    then some (u,w,m-4-u-w) else none) = some (u,w,v)
  rw [hV, ite_eq_left ⟨hm,hbudget⟩]
#print axioms paschDegreeProfiles_complete
end ShanDenseSemantics
