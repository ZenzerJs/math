import ShanDenseSearchCompleteness


namespace ShanDenseSemantics

def hasTwoOn (V : List Nat) (t : Mask) : Bool :=
  V.any (fun i => V.any (fun j => decide (i < j) &&
    (t.testBit i && t.testBit j)))

theorem hasTwoOn_true {V : List Nat} {t : Mask} :
    hasTwoOn V t = true ↔
      ∃ i ∈ V, ∃ j ∈ V, i < j ∧ t.testBit i = true ∧ t.testBit j = true := by
  simp [hasTwoOn, Bool.and_eq_true]

theorem pair_owner_bit_at {a b c x : Nat} :
    (pairMask a b ||| vertexMask c).testBit x = true ↔ a = x ∨ b = x ∨ c = x := by
  simp [pairMask, vertexMask, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_eq_true, or_assoc]

theorem slot_tag_hasTwoOn {seed U V : List Nat}
    (hsep : ∀ i ∈ U, i ∉ V) :
    ∀ s ∈ ShanDenseSearch.slotFamily seed U V, ∀ t ∈ s.2, s.1 = hasTwoOn V t := by
  intro s hs t ht
  unfold ShanDenseSearch.slotFamily at hs
  rcases List.mem_append.mp hs with hf | ha
  · rcases List.mem_map.mp hf with ⟨p,hp,rfl⟩
    rcases chooseTwo_pair_of_mem (List.mem_filter.mp hp).1 with ⟨i,hi,j,hj,hlt,rfl⟩
    rcases List.mem_map.mp ht with ⟨owner,_,rfl⟩
    symm
    exact hasTwoOn_true.mpr ⟨i,hi,j,hj,hlt, pair_owner_bit_at.mpr (.inl rfl),
      pair_owner_bit_at.mpr (.inr (.inl rfl))⟩
  · rcases List.mem_map.mp ha with ⟨p,hp,rfl⟩
    rcases chooseTwo_pair_of_mem (List.mem_filter.mp hp).1 with ⟨i,hi,j,hj,_,rfl⟩
    rcases List.mem_map.mp ht with ⟨owner,_,rfl⟩
    change false = hasTwoOn V (pairMask i j ||| vertexMask owner)
    cases hv : hasTwoOn V (pairMask i j ||| vertexMask owner)
    · rfl
    · exfalso
      obtain ⟨x,hx,y,hy,hxy,hxb,hyb⟩ := hasTwoOn_true.mp hv
      have owner_eq (v : Nat) (hvV : v ∈ V)
          (hvbit : (pairMask i j ||| vertexMask owner).testBit v = true) : owner = v := by
        rcases pair_owner_bit_at.mp hvbit with h | h | h
        · exact False.elim (hsep i hi (h.symm ▸ hvV))
        · exact False.elim (hsep j hj (h.symm ▸ hvV))
        · exact h
      exact (Nat.ne_of_lt hxy) ((owner_eq x hx hxb).symm.trans (owner_eq y hy hyb))

def ALabels : List Nat := List.range 7
def FLabels : List Nat := (List.range 7).map (· + 7)

theorem ALabels_mem {i : Nat} : i ∈ ALabels ↔ i < 7 := by
  simp [ALabels]

theorem FLabels_mem {i : Nat} : i ∈ FLabels ↔ 7 ≤ i ∧ i < 14 := by
  simp only [FLabels, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨i-7, by omega, by omega⟩

theorem ALabels_sep : ∀ i ∈ ALabels, i ∉ FLabels := by
  intro i hu hv
  exact (Nat.not_le_of_lt (ALabels_mem.mp hu)) (FLabels_mem.mp hv).1

theorem AFLabels_cover : ∀ i < 14, i ∈ ALabels ∨ i ∈ FLabels := by
  intro i hi
  by_cases h : i < 7
  · exact .inl (ALabels_mem.mpr h)
  · exact .inr (FLabels_mem.mpr ⟨by omega,hi⟩)

theorem mixedFits {seed H E : List Mask}
    (hn : E.Nodup) (hsub : E ⊆ H)
    (hseed : seed ⊆ H) (hnotSeed : ∀ t ∈ E, t ∉ seed)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) → t ∈ seed)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) → t ∈ seed) :
    ∃ Z, ShanDenseSearch.Fits (ShanDenseSearch.slotFamily seed ALabels FLabels) Z ∧
      (Z.map Prod.snd).Perm E ∧
      ∀ b : Bool, ShanDenseSearch.pCount Z b (fun _ => true) =
        E.countP (fun t => hasTwoOn FLabels t == b) := by
  have hcov : ∀ t ∈ E, ∃ s ∈ ShanDenseSearch.slotFamily seed ALabels FLabels, t ∈ s.2 := by
    intro t ht
    have htH := hsub ht
    exact mixed_slot_coverage AFLabels_cover hseed hlin htH (htr t htH) (hnotSeed t ht)
      (hPureA t htH) (hPureF t htH)
  have hunq : ∀ s ∈ ShanDenseSearch.slotFamily seed ALabels FLabels,
      ∀ x ∈ E, ∀ y ∈ E, x ∈ s.2 → y ∈ s.2 → x = y := by
    intro s hs x hx y hy hxs hys
    exact slot_at_most_one
      (fun i hi => Nat.lt_trans (ALabels_mem.mp hi) (by decide))
      (fun i hi => (FLabels_mem.mp hi).2) hlin hs (hsub hx) (hsub hy) hxs hys
  obtain ⟨Z,hFit,hPerm⟩ := ShanDenseSearch.exists_fits_perm_of_coverage hn hcov hunq
  refine ⟨Z,hFit,hPerm,?_⟩
  intro b
  rw [hFit.pCount_tag (hasTwoOn FLabels) (slot_tag_hasTwoOn ALabels_sep) b,
    hPerm.countP_eq]

theorem normalized_fano_row_true {H E : List Mask} {m u w : Nat}
    (hperm : ((ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed) ++ E).Perm H)
    (hN : H.Nodup)
    (htr : ∀ t ∈ H, triple t) (hlin : Linear H)
    (hnot : ¬HasFour H) (hres : RemainderBound 4 H) (hdeg : MinDegree H)
    (hPureA : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ ALabels) →
      t ∈ ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed)
    (hPureF : ∀ t ∈ H, (∀ x : Label, bit t x → x.val ∈ FLabels) →
      t ∈ ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed)
    (hF : E.countP (fun t => hasTwoOn FLabels t == true) = w)
    (hA : E.countP (fun t => hasTwoOn FLabels t == false) = m - 4 - u - w) :
    ShanDenseSearch.fanoRow m u w = true := by
  let seed := ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed
  have hbaseN : (seed ++ E).Nodup := hperm.symm.nodup hN
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hbaseN
  have hsubE : E ⊆ H := fun e he => hperm.mem_iff.mp (List.mem_append_right _ he)
  have hsubSeed : seed ⊆ H := fun e he => hperm.mem_iff.mp (List.mem_append_left _ he)
  have hsep : ∀ t ∈ E, t ∉ seed := fun t htE htS => hsE _ htS _ htE rfl
  obtain ⟨Z,hFit,hPermZ,hcnt⟩ :=
    mixedFits heN hsubE hsubSeed hsep htr hlin hPureA hPureF
  have hnewPerm : (seed ++ Z.map Prod.snd).Perm H :=
    (hPermZ.append_left seed).trans hperm
  have hM : ∀ e ∈ seed ++ Z.map Prod.snd, e ∈ H :=
    fun e he => hnewPerm.mem_iff.mp he
  have hN' : (seed ++ Z.map Prod.snd).Nodup := hnewPerm.symm.nodup hN
  have hD' : ShanDenseSearch.minDegree (seed ++ Z.map Prod.snd) = true := by
    rw [ShanDenseSearch.minDegree_perm hnewPerm]
    exact (search_minDegree_iff H).mpr hdeg
  rw [← hcnt true] at hF
  rw [← hcnt false] at hA
  exact ShanDenseSearch.fanoRow_of_fits (coherent_of_semantics htr hlin hnot hres)
    hFit hM hN' hD' hF hA

#print axioms slot_tag_hasTwoOn
#print axioms mixedFits
#print axioms normalized_fano_row_true
end ShanDenseSemantics


namespace ShanDenseSemantics

def pureALinks : List Mask := [73,81,97,74,82,98,76,84,100]

def prepureA (t : Mask) : Bool :=
  ((support t).length == 3) && t != 7 && t != 56 &&
  linearPairB t 7 && linearPairB t 56

private def pureAcheck : Bool :=
  (List.range 128).all (fun t => !prepureA t || pureALinks.contains t)

set_option maxHeartbeats 0 in
private theorem pureAcheck_true : pureAcheck = true := by decide +kernel

theorem all_bits_A_lt {t : Mask} (ht : triple t)
    (hA : ∀ i : Label, bit t i → i.val ∈ ALabels) : t < 128 := by
  by_cases h : t < 128
  · exact h
  exfalso
  have hh : t ≥ 2^7 := Nat.le_of_not_gt h
  obtain ⟨i,hi,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hh
  have hi14 : i < 14 := by
    by_cases hx : i < 14
    · exact hx
    · have hp : t < 2^i := Nat.lt_of_lt_of_le ht.1
        (Nat.pow_le_pow_right (n := 2) (by decide) (by omega))
      have hn := Nat.testBit_lt_two_pow hp
      simp [hn] at hbit
  have h7 := ALabels_mem.mp (hA ⟨i,hi14⟩ hbit)
  change i < 7 at h7
  omega

theorem pureA_extra_classification {t : Mask} (ht : triple t)
    (hA : ∀ i : Label, bit t i → i.val ∈ ALabels)
    (hne7 : t ≠ 7) (hne56 : t ≠ 56)
    (h7 : oneCommon t 7) (h56 : oneCommon t 56) :
    t ∈ pureALinks := by
  have hn : t < 128 := all_bits_A_lt ht hA
  have hct := List.all_eq_true.mp pureAcheck_true t (List.mem_range.mpr hn)
  have hlt7 := (linearPairB_eq_true ht.1).mpr h7
  have hlt56 := (linearPairB_eq_true ht.1).mpr h56
  have hs := ht.2
  simpa [prepureA, hs, hne7, hne56, hlt7, hlt56] using hct

#print axioms pureA_extra_classification
end ShanDenseSemantics

