import ShanDenseFanoU3W7
import ShanDenseFanoFourRoles
namespace ShanDenseSemantics
structure FanoSemanticRow (m u w : Nat) (H E : List Mask) : Prop where
  perm : ((ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed) ++ E).Perm H
  nodup : H.Nodup
  triples : ∀ t ∈ H, triple t
  linear : Linear H
  noFour : ¬HasFour H
  residue : RemainderBound 4 H
  deg : MinDegree H
  pureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ (ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed)
  pureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ (ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed)
  countF : E.countP (fun t => hasTwoOn FLabels t == true) = w
  countA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 4 - u - w

private def normSeed (u : Nat) : List Mask :=
  ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed

private def normSlots (u : Nat) : List ShanDenseSearch.Slot :=
  ShanDenseSearch.slotFamily (normSeed u) ALabels FLabels

set_option maxHeartbeats 0 in
private theorem small_normal_shapes :
    ∀ u : Fin 6, 2 ≤ u.val →
    (normSeed u.val).length = u.val + 4 ∧
    ShanDenseSearch.sCount (normSlots u.val) true (fun _ => true) = 9 ∧
    ShanDenseSearch.sCount (normSlots u.val) false (fun _ => true) = 21 - 3*u.val := by
  decide +kernel

theorem normalized_fano_semantic_bounds {H E : List Mask} {m u : Nat}
    (hm : H.length = m) (hu₁ : 2 ≤ u) (hu₂ : u ≤ 5)
    (hperm : ((ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed) ++ E).Perm H)
    (hN : H.Nodup) (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hnot : ¬HasFour H) (hres : RemainderBound 4 H) (hdeg : MinDegree H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) →
      t ∈ ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) →
      t ∈ ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed) :
    ∃ w : Nat, w ≤ 9 ∧ m + 2*u ≤ 25+w ∧ FanoSemanticRow m u w H E := by
  let seed := normSeed u
  have hbaseN : (seed ++ E).Nodup := hperm.symm.nodup hN
  obtain ⟨_,heN,hsE⟩ := List.nodup_append.mp hbaseN
  have hsubE : E ⊆ H := fun e he => hperm.mem_iff.mp (List.mem_append_right _ he)
  have hsubSeed : seed ⊆ H := fun e he => hperm.mem_iff.mp (List.mem_append_left _ he)
  have hsep : ∀ t ∈ E, t ∉ seed := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hFit,_,hcnt⟩ :=
    mixedFits heN hsubE hsubSeed hsep htr hlin hPureA hPureF
  have hShape := small_normal_shapes ⟨u,by omega⟩ hu₁
  change seed.length = u+4 ∧
    ShanDenseSearch.sCount (normSlots u) true (fun _ => true) = 9 ∧
    ShanDenseSearch.sCount (normSlots u) false (fun _ => true) = 21-3*u at hShape
  have hw := ShanDenseSearch.fits_count hFit true (fun _ => true)
  have hv := ShanDenseSearch.fits_count hFit false (fun _ => true)
  change ShanDenseSearch.pCount Z true (fun _ => true) ≤
    ShanDenseSearch.sCount (normSlots u) true (fun _ => true) at hw
  change ShanDenseSearch.pCount Z false (fun _ => true) ≤
    ShanDenseSearch.sCount (normSlots u) false (fun _ => true) at hv
  rw [hcnt true,hShape.2.1] at hw
  rw [hcnt false,hShape.2.2] at hv
  let w := E.countP (fun t => hasTwoOn FLabels t == true)
  let v := E.countP (fun t => hasTwoOn FLabels t == false)
  change w ≤ 9 at hw
  change v ≤ 21-3*u at hv
  have hSum := bool_count_partition E (hasTwoOn FLabels)
  change w+v = E.length at hSum
  have hLen := hperm.length_eq
  change (seed ++ E).length = H.length at hLen
  rw [List.length_append,hShape.1,hm] at hLen
  refine ⟨w,hw,by omega,?_⟩
  refine ⟨hperm,hN,htr,hlin,hnot,hres,hdeg,hPureA,hPureF,rfl,?_⟩
  change v = m-4-u-w
  omega
private def pureABit (t : Mask) : Bool := (support t).all (fun i => decide (i.val < 7))

private theorem pureABit_iff (t : Mask) :
    pureABit t = true ↔ ∀ i : Label, bit t i → i.val ∈ ALabels := by
  simp [pureABit, mem_support, ALabels_mem]

set_option maxHeartbeats 0 in
private theorem small_seed_nodup : ∀ u : Fin 6, 2 ≤ u.val → (normSeed u.val).Nodup := by
  decide +kernel

theorem canon_fano_semantic_after_pureA_renaming {H : List Mask} {m : Nat}
    (hm : H.length = m) (hbase : baseFano ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) :
    ∃ u w : Nat, 2 ≤ u ∧ u ≤ 5 ∧ w ≤ 9 ∧ m+2*u ≤ 25+w ∧
      (∃ HH E : List Mask, FanoSemanticRow m u w HH E) := by
  let EA := H.filter (fun t => pureABit t && t != 7 && t != 56)
  have hEAinfo (t : Mask) : t ∈ EA ↔ t ∈ H ∧
      (∀ i : Label, bit t i → i.val ∈ ALabels) ∧ t ≠ 7 ∧ t ≠ 56 := by
    simp [EA, Bool.and_eq_true, pureABit_iff, and_assoc]
  have hEA_N : EA.Nodup := hn.filter _
  have hEA_sub : EA ⊆ pureALinks := by
    intro t ht
    obtain ⟨htH,htA,ht7,ht56⟩ := (hEAinfo t).mp ht
    exact pureA_extra_classification (htr t htH) htA ht7 ht56
      (hlin t htH 7 (hbase (by decide)) ht7)
      (hlin t htH 56 (hbase (by decide)) ht56)
  have hEA_bound : ∀ t ∈ EA, t < 2^14 := fun t ht => (htr t ((hEAinfo t).mp ht).1).1
  have hEA_lin : Linear EA := fun x hx y hy hxne =>
    hlin x ((hEAinfo x).mp hx).1 y ((hEAinfo y).mp hy).1 hxne
  have hEA_len := pureA_normalize_length hEA_N hEA_sub hEA_bound hEA_lin
  obtain ⟨l,r,hEA_p⟩ := pureA_normalize hEA_N hEA_sub hEA_bound hEA_lin
  let f := aPerm l r
  have hf : Function.Injective f := aPerm_injective l r
  have hf' : Function.Surjective f := aPerm_surjective l r
  let HH := H.map (renameMask f)
  let u := EA.length + 2
  have hu₁ : 2 ≤ u := by omega
  have hu₂ : u ≤ 5 := by omega
  let seed := normSeed u
  have huEq : u - 2 = EA.length := by dsimp [u]; omega
  have hseedform : seed = [7,56] ++ ([73,82,100].take EA.length) ++ ShanDenseSearch.fanoSeed := by
    simp [seed,normSeed,ShanDenseSearch.aSeed,huEq]
  have hbaseImg : baseFano.map (renameMask f) = baseFano := aPerm_preserves_seed l r
  have hbase_in_seed : baseFano ⊆ seed := by
    intro t ht
    rw [hseedform, List.mem_append, List.mem_append]
    rcases List.mem_append.mp ht with h | h
    · exact .inl (.inl h)
    · exact .inr h
  have hmiddle_in_seed : [73,82,100].take EA.length ⊆ seed := by
    intro t ht
    rw [hseedform, List.mem_append, List.mem_append]
    exact .inl (.inr ht)
  have hhBase : baseFano ⊆ HH := by
    intro t ht
    rw [← hbaseImg] at ht
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ht
    exact List.mem_map.mpr ⟨p,hbase hp,he⟩
  have hhMid : [73,82,100].take EA.length ⊆ HH := by
    intro t ht
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (hEA_p.mem_iff.mpr ht)
    exact List.mem_map.mpr ⟨p,((hEAinfo p).mp hp).1,he⟩
  have hseedSub : seed ⊆ HH := by
    intro t ht
    rw [hseedform,List.mem_append,List.mem_append] at ht
    rcases ht with (h | h) | h
    · exact hhBase (List.mem_append_left _ h)
    · exact hhMid h
    · exact hhBase (List.mem_append_right _ h)
  have hPureA : ∀ t ∈ HH, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed := by
    intro t ht hA
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hAp : ∀ x : Label, bit p x → x.val ∈ ALabels := by
      intro x hx
      have hh := ALabels_mem.mp (hA (f x) ((bit_rename_at hf).mpr hx))
      exact ALabels_mem.mpr ((aPerm_preserves_A l r x).mp hh)
    by_cases he : p = 7 ∨ p = 56
    · have hpBase : p ∈ baseFano := by
        rcases he with h7 | h56 <;> subst p <;> decide
      apply hbase_in_seed
      rw [← hbaseImg]
      exact List.mem_map.mpr ⟨p,hpBase,rfl⟩
    · have hpEA := (hEAinfo p).mpr ⟨hp,hAp,fun h => he (.inl h),fun h => he (.inr h)⟩
      exact hmiddle_in_seed (hEA_p.mem_iff.mp (List.mem_map.mpr ⟨p,hpEA,rfl⟩))
  have hHHcap := rename_remainderBound hf (fun t ht => (htr t ht).1) hcap
  have hPureF : ∀ t ∈ HH, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed := by
    intro t ht hF
    exact hbase_in_seed (List.mem_append_right _ (only_fanoSeed_on_F hhBase hHHcap ht hF))
  have hseedN : seed.Nodup := small_seed_nodup ⟨u,by omega⟩ hu₁
  have hHHN := rename_nodup hf (fun t ht => (htr t ht).1) hn
  let E := HH.filter (fun t => !seed.contains t)
  have hEinfo (t : Mask) : t ∈ E ↔ t ∈ HH ∧ t ∉ seed := by simp [E]
  have hEH : (seed ++ E).Perm HH := by
    apply (List.perm_ext_iff_of_nodup _ hHHN).mpr
    · intro t
      constructor
      · intro ht
        rcases List.mem_append.mp ht with h | h
        · exact hseedSub h
        · exact ((hEinfo t).mp h).1
      · intro ht
        by_cases hs : t ∈ seed
        · exact List.mem_append_left _ hs
        · exact List.mem_append_right _ ((hEinfo t).mpr ⟨ht,hs⟩)
    · apply List.nodup_append.mpr
      refine ⟨hseedN,hHHN.filter _,?_⟩
      intro x hx y hy h
      subst y
      exact ((hEinfo x).mp hy).2 hx
  have hHHtr : ∀ t ∈ HH, triple t := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hf (htr p hp)
  have hHHm : HH.length = m := by simpa [HH] using hm
  obtain ⟨w,hw,hw',hrow⟩ := normalized_fano_semantic_bounds hHHm hu₁ hu₂ hEH hHHN hHHtr
    (rename_linear hf hlin) (rename_noFour hf (fun t ht => (htr t ht).1) hno)
    hHHcap (rename_minDegree hf hf' hdeg) hPureA hPureF
  exact ⟨u,w,hu₁,hu₂,hw,hw',HH,E,hrow⟩

def FanoSemanticRowsChecked : Prop :=
  ∀ m u w : Nat, (m = 24 ∨ m = 25) → 2 ≤ u → u ≤ 5 → w ≤ 9 →
    m+2*u ≤ 25+w → ∀ H E, ¬FanoSemanticRow m u w H E

theorem FanoSemanticRow.toU3W7 {m : Nat} {H E : List Mask} (h : FanoSemanticRow m 3 7 H E) :
    ShanDenseSearch.DataU3W7 m H E := by
  refine ⟨h.perm,h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.pureA,h.pureF,h.countF,?_⟩
  have hc := h.countA
  omega
theorem exclude_literal_fanoFour_if_semantic_rows {H : List Mask} (rows : FanoSemanticRowsChecked)
    (hm : H.length = 24 ∨ H.length = 25) (hbase : baseFano ⊆ H) (hn : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hno : ¬HasFour H) (hcap : RemainderBound 4 H) (hdeg : MinDegree H) : False := by
  obtain ⟨u,w,hu₁,hu₂,hw₁,hw₂,HH,E,hrow⟩ :=
    canon_fano_semantic_after_pureA_renaming rfl hbase hn htr hlin hno hcap hdeg
  exact rows H.length u w hm hu₁ hu₂ hw₁ hw₂ HH E hrow
theorem exclude_relabelled_fanoFour_if_semantic_rows {H : List Mask} (rows : FanoSemanticRowsChecked)
    (hm : H.length = 24 ∨ H.length = 25) (hpattern : FanoFourPattern H) (hn : H.Nodup)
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
  have hK : baseFano ⊆ K := by
    intro t ht
    have hb : t < 2^14 := of_decide_eq_true (List.all_eq_true.mp (show baseFano.all (fun x => x < 2^14) = true by decide +kernel) t ht)
    exact List.mem_map.mpr ⟨renameMask f t,hsub t ht,rename_left_inverse hf hg hgf hb⟩
  have hm' : K.length = 24 ∨ K.length = 25 := by simpa [K] using hm
  have htr' : ∀ t ∈ K, triple t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hg (htr q hq)
  exact exclude_literal_fanoFour_if_semantic_rows rows hm' hK
    (rename_nodup hg (fun t ht => (htr t ht).1) hn) htr'
    (rename_linear hg hlin) (rename_noFour hg (fun t ht => (htr t ht).1) hno)
    (rename_remainderBound hg (fun t ht => (htr t ht).1) hcap)
    (rename_minDegree hg hgs hdeg)

#print axioms exclude_relabelled_fanoFour_if_semantic_rows
#print axioms FanoSemanticRow.toU3W7
end ShanDenseSemantics
