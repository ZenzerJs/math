import ShanDensePaschWrapper
namespace ShanDenseSemantics
structure BBPhysical (m u w v : Nat) (H D E : List Mask) : Prop where
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  perm : (paschPartialSeed D ++ E).Perm H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschA) → t ∈ paschPartialSeed D
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ paschF) → t ∈ paschPartialSeed D
  dSub : D.Sublist paschPureADomain
  pureCount : D.length + 2 = u
  countF : E.countP (fun t => hasTwoOn paschF t == true) = w
  countA : E.countP (fun t => hasTwoOn paschF t == false) = v
  edgeCount : H.length = m

private def bbAvailableA (L : List Mask) : List Mask :=
  (ShanDenseSearch.chooseTwo paschA).filter (fun p => L.all (linearPairB p))
theorem bb_literal_pasch_witness {H : List Mask} (hm : 24 ≤ H.length)
    (hbase : basePasch ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) :
    ∃ (D E : List Mask) (w v : Nat),
      (D.length+2,w,v) ∈ paschDegreeProfiles H.length ∧ BBPhysical H.length (D.length+2) w v H D E := by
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
  change v ≤ (bbAvailableA low).length at hv
  have hpBudget : (bbAvailableA low).length + 3*low.length = 28 :=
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
  refine ⟨D,E,w,v,paschDegreeProfiles_complete (by omega) (by omega) hw (by omega) (by omega),?_⟩
  exact ⟨hn,htr,hlin,hno,hcap,hdeg,hEperm,hPureA,hPureF,hDsub,rfl,rfl,rfl,rfl⟩
abbrev BBProfile := Nat × Nat × Nat × Nat
def bbDone : List BBProfile := [(24,3,0,17),(24,4,0,16),(24,4,1,15),(24,4,2,14),(24,4,3,13),(24,5,2,13),(24,5,3,12),(25,3,0,18),(25,3,1,17),(25,3,3,15),(25,4,1,16),(25,4,2,15),(25,4,3,14),(25,5,3,13)]
def bbRest : List BBProfile := [(24,2,0,18),(24,2,1,17),(24,2,2,16),(24,2,3,15),(24,3,1,16),(24,3,2,15),(24,3,3,14),(25,2,0,19),(25,2,1,18),(25,2,2,17),(25,2,3,16),(25,3,2,16)]

theorem bbSplit {m u w v : Nat} (hm : m=24 ∨ m=25) (h : (u,w,v) ∈ paschDegreeProfiles m) :
    (m,u,w,v) ∈ bbDone ∨ (m,u,w,v) ∈ bbRest := by
  rcases hm with rfl | rfl
  · have hall : (paschDegreeProfiles 24).all (fun p => decide ((24,p) ∈ bbDone ∨ (24,p) ∈ bbRest)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall _ h)
  · have hall : (paschDegreeProfiles 25).all (fun p => decide ((25,p) ∈ bbDone ∨ (25,p) ∈ bbRest)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall _ h)

def BBRows (L : List BBProfile) : Prop :=
  ∀ m u w v, (m,u,w,v) ∈ L → ∀ H D E, ¬ BBPhysical m u w v H D E

theorem bb_exclude_literal {H : List Mask} (done : BBRows bbDone) (rest : BBRows bbRest)
    (hm : H.length=24 ∨ H.length=25) (hbase : basePasch ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H) (hno : ¬HasFour H)
    (hcap : RemainderBound 4 H) (hdeg : MinDegree H) : False := by
  obtain ⟨D,E,w,v,hmemb,hphys⟩ := bb_literal_pasch_witness (by omega) hbase hn htr hlin hno hcap hdeg
  rcases bbSplit hm hmemb with h | h
  · exact done _ _ _ _ h H D E hphys
  · exact rest _ _ _ _ h H D E hphys
private theorem bb_basePasch_all_bounded : basePasch.all (fun t => decide (t < 2^14)) = true := by
  decide +kernel

theorem bb_exclude_relabelled {H : List Mask} (done : BBRows bbDone) (rest : BBRows bbRest)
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
    have hb : t < 2^14 := of_decide_eq_true (List.all_eq_true.mp bb_basePasch_all_bounded t ht)
    exact List.mem_map.mpr ⟨renameMask f t,hsub t ht,rename_left_inverse hf hg hgf hb⟩
  have hm' : K.length = 24 ∨ K.length = 25 := by simpa [K] using hm
  have htr' : ∀ t ∈ K, triple t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hg (htr q hq)
  exact bb_exclude_literal done rest hm' hK
    (rename_nodup hg (fun t ht => (htr t ht).1) hn) htr'
    (rename_linear hg hlin) (rename_noFour hg (fun t ht => (htr t ht).1) hno)
    (rename_remainderBound hg (fun t ht => (htr t ht).1) hcap)
    (rename_minDegree hg hgs hdeg)

#print axioms bb_exclude_relabelled
end ShanDenseSemantics
