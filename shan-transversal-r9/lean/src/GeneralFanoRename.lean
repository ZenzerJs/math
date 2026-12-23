import ShanDenseFanoSemanticCensus

namespace ShanDenseSemantics

private theorem hasTwo_of_ne {t : Mask} {a b : Nat} (ha : a ∈ FLabels)
    (hb : b ∈ FLabels) (hne : a ≠ b) (hta : t.testBit a = true)
    (htb : t.testBit b = true) : hasTwoOn FLabels t = true := by
  rw [hasTwoOn_true]
  by_cases h : a < b
  · exact ⟨a,ha,b,hb,h,hta,htb⟩
  · exact ⟨b,hb,a,ha,by omega,htb,hta⟩

theorem FanoSemanticRow.renameRow {m u w : Nat} {H E : List Mask}
    (h : FanoSemanticRow m u w H E)
    (f : Label → Label) (hi : Function.Injective f) (hs : Function.Surjective f)
    (hside : ∀ x, (f x).val < 7 ↔ x.val < 7)
    (hp : ((ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed).map
      (renameMask f)).Perm (ShanDenseSearch.aSeed u ++ ShanDenseSearch.fanoSeed)) :
    FanoSemanticRow m u w (H.map (renameMask f)) (E.map (renameMask f)) := by
  let g := renameMask f
  have htBound (t : Mask) (ht : t ∈ H) := (h.triples t ht).1
  have hFL (x : Label) : (f x).val ∈ FLabels ↔ x.val ∈ FLabels := by
    simp only [FLabels_mem]
    have hx := x.isLt
    have hy := (f x).isLt
    specialize hside x
    omega
  have htag (t : Mask) : hasTwoOn FLabels (g t) = hasTwoOn FLabels t := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := hasTwoOn_true.mp hz
      obtain ⟨x,hx⟩ := hs (⟨a,(FLabels_mem.mp ha).2⟩ : Label)
      obtain ⟨y,hy⟩ := hs (⟨b,(FLabels_mem.mp hb).2⟩ : Label)
      have hxv : (f x).val = a := congrArg Fin.val hx
      have hyv : (f y).val = b := congrArg Fin.val hy
      have hxa : (f x).val ∈ FLabels := hxv ▸ ha
      have hyb : (f y).val ∈ FLabels := hyv ▸ hb
      have htX := testBit_rename_at hi t x
      have htY := testBit_rename_at hi t y
      rw [hxv] at htX
      rw [hyv] at htY
      apply hasTwo_of_ne ((hFL x).mp hxa) ((hFL y).mp hyb) ?_
        (htX.symm.trans ha') (htY.symm.trans hb')
      intro e
      have xy : x = y := Fin.ext e
      exact (Nat.ne_of_lt hab) (hxv.symm.trans ((congrArg (fun z => (f z).val) xy).trans hyv))
    · intro hz
      obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := hasTwoOn_true.mp hz
      let x : Label := ⟨a,(FLabels_mem.mp ha).2⟩
      let y : Label := ⟨b,(FLabels_mem.mp hb).2⟩
      apply hasTwo_of_ne ((hFL x).mpr ha) ((hFL y).mpr hb) ?_
        ((testBit_rename_at hi t x).trans ha') ((testBit_rename_at hi t y).trans hb')
      intro e
      exact (Nat.ne_of_lt hab) (congrArg Fin.val (hi (Fin.ext e)))
  refine ⟨?_, rename_nodup hi htBound h.nodup, ?_, rename_linear hi h.linear,
    rename_noFour hi htBound h.noFour, rename_remainderBound hi htBound h.residue,
    rename_minDegree hi hs h.deg, ?_, ?_, ?_, ?_⟩
  · have z := hp.symm.append_right (E.map g)
    have ex := h.perm.map g
    rw [List.map_append] at ex
    exact z.trans ex
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact rename_triple hi (h.triples _ ha)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haa : ∀ x : Label, bit a x → x.val ∈ ALabels := by
      intro x hx
      have hh := htp (f x) ((bit_rename_at hi).mpr hx)
      exact ALabels_mem.mpr ((hside x).mp (ALabels_mem.mp hh))
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureA a ha haa,rfl⟩)
  · intro t ht htp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have haa : ∀ x : Label, bit a x → x.val ∈ FLabels := by
      intro x hx
      exact (hFL x).mp (htp (f x) ((bit_rename_at hi).mpr hx))
    exact hp.mem_iff.mp (List.mem_map.mpr ⟨a,h.pureF a ha haa,rfl⟩)
  · rw [List.countP_map]
    simpa [Function.comp_def, g, htag] using h.countF
  · rw [List.countP_map]
    simpa [Function.comp_def, g, htag] using h.countA

#print axioms FanoSemanticRow.renameRow
end ShanDenseSemantics
