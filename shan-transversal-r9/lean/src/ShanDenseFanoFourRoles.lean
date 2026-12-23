import ShanDenseFanoFourBridge


namespace ShanDenseSemantics

theorem mask_eq_of_bits {a b : Mask} (ha : a < 2^14) (hb : b < 2^14)
    (h : ∀ i : Label, bit a i ↔ bit b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 14
  · exact Bool.eq_iff_iff.mpr (h ⟨i,hi⟩)
  · have hp : 2^14 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hp)]

theorem rename_encode (f : Label → Label) (L : List Label) :
    renameMask f (encodeLabels L) = encodeLabels (L.map f) := by
  apply mask_eq_of_bits (rename_lt f _) (encodeLabels_lt _)
  intro i
  rw [bit_rename, bit_encodeLabels, List.mem_map]
  simp only [bit_encodeLabels]

theorem rename_left_inverse {f g : Label → Label}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hi : ∀ i, g (f i) = i) {t : Mask} (ht : t < 2^14) :
    renameMask g (renameMask f t) = t := by
  apply mask_eq_of_bits (rename_lt g _) ht
  intro i
  calc
    bit (renameMask g (renameMask f t)) i ↔
        bit (renameMask g (renameMask f t)) (g (f i)) := by rw [hi i]
    _ ↔ bit (renameMask f t) (f i) := bit_rename_at hg
    _ ↔ bit t i := bit_rename_at hf

def FanoFourPattern (H : List Mask) : Prop :=
  ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
    ∀ t ∈ baseFano, renameMask f t ∈ H

theorem fanoFourPattern_of_named_roles {H : List Mask} (f : Label → Label)
    (hi : Function.Injective f) (hs : Function.Surjective f)
    (hA : encodeLabels [f 0,f 1,f 2] ∈ H)
    (hB : encodeLabels [f 3,f 4,f 5] ∈ H)
    (h1 : encodeLabels [f 7,f 8,f 9] ∈ H)
    (h2 : encodeLabels [f 7,f 10,f 11] ∈ H)
    (h3 : encodeLabels [f 7,f 12,f 13] ∈ H)
    (h4 : encodeLabels [f 8,f 10,f 12] ∈ H) : FanoFourPattern H := by
  refine ⟨f,hi,hs,?_⟩
  intro t ht
  simp [baseFano, ShanDenseSearch.fanoSeed] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · change renameMask f (encodeLabels ([0,1,2] : List Label)) ∈ H
    rw [rename_encode]
    exact hA
  · change renameMask f (encodeLabels ([3,4,5] : List Label)) ∈ H
    rw [rename_encode]
    exact hB
  · change renameMask f (encodeLabels ([7,8,9] : List Label)) ∈ H
    rw [rename_encode]
    exact h1
  · change renameMask f (encodeLabels ([7,10,11] : List Label)) ∈ H
    rw [rename_encode]
    exact h2
  · change renameMask f (encodeLabels ([7,12,13] : List Label)) ∈ H
    rw [rename_encode]
    exact h3
  · change renameMask f (encodeLabels ([8,10,12] : List Label)) ∈ H
    rw [rename_encode]
    exact h4

private theorem baseFano_all_bounded : baseFano.all (fun t => decide (t < 2^14)) = true := by
  decide +kernel

theorem exclude_relabelled_fanoFour_if_rows {H : List Mask} (rows : FanoRowsChecked)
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
    have hb : t < 2^14 := of_decide_eq_true (List.all_eq_true.mp baseFano_all_bounded t ht)
    exact List.mem_map.mpr ⟨renameMask f t,hsub t ht,rename_left_inverse hf hg hgf hb⟩
  have hm' : K.length = 24 ∨ K.length = 25 := by simpa [K] using hm
  have htr' : ∀ t ∈ K, triple t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hg (htr q hq)
  exact exclude_literal_fanoFour_if_rows rows hm' hK
    (rename_nodup hg (fun t ht => (htr t ht).1) hn) htr'
    (rename_linear hg hlin) (rename_noFour hg (fun t ht => (htr t ht).1) hno)
    (rename_remainderBound hg (fun t ht => (htr t ht).1) hcap)
    (rename_minDegree hg hgs hdeg)

#print axioms fanoFourPattern_of_named_roles
#print axioms exclude_relabelled_fanoFour_if_rows
end ShanDenseSemantics
