import ShanDenseResidueUpperSeven

namespace ShanDenseSemantics

structure ResidualFano (F : List Mask) : Prop where
  length_eq : F.length = 7
  nodup : F.Nodup
  triples : ∀ t ∈ F, triple t
  linear : Linear F
  labels_eq : (usedLabels F).length = 7
  degree_three : ∀ p ∈ usedLabels F, labelDegree F p = 3
  pair_line : ∀ p ∈ usedLabels F, ∀ q ∈ usedLabels F, p ≠ q →
    ∃ t ∈ F, bit t p ∧ bit t q ∧ ∀ e ∈ F, bit e p → bit e q → e = t

theorem seven_residue_has_design {H : List Mask} {a b : Mask}
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hn : ¬HasFour H)
    (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b)
    (h7 : (residue H a b).length = 7) : ResidualFano (residue H a b) := by
  refine ⟨h7,hN.filter _,fun t ht => htr t (mem_residue.mp ht).1,
    fun p hp q hq => hl p (mem_residue.mp hp).1 q (mem_residue.mp hq).1,
    usedLabels_seven htr hl hN hn ha hb hab h7,?_,?_⟩
  · intro p hp
    obtain ⟨e,he,hp'⟩ := mem_usedLabels.mp hp
    exact degree_three_on_seven_residue htr hl hN hn ha hb hab h7 he hp'
  · intro p hp q hq hneq
    exact seven_residue_pair_completed_unique htr hl hN hn ha hb hab h7 hp hq hneq

def fanoStar (F : List Mask) (p : Label) : List Mask :=
  F.filter (fun e => e.testBit p.val)

theorem mem_fanoStar {F : List Mask} {p : Label} {e : Mask} :
    e ∈ fanoStar F p ↔ e ∈ F ∧ bit e p := List.mem_filter

theorem fano_star_pair_exclusion {F : List Mask} (D : ResidualFano F)
    {p q : Label} (hp : p ∈ usedLabels F) (hq : q ∈ usedLabels F) (hpq : p ≠ q) :
    ((fanoStar F q).filter (fun e => !e.testBit p.val)).length = 2 := by
  obtain ⟨t,ht,htp,htq,hu⟩ := D.pair_line p hp q hq hpq
  let Q := fanoStar F q
  have hQ : Q.Nodup := D.nodup.filter _
  have hQlen : Q.length = 3 := D.degree_three q hq
  have htQ : t ∈ Q := mem_fanoStar.mpr ⟨ht,htq⟩
  have hperm : (Q.filter (fun e => !e.testBit p.val)).Perm (Q.erase t) := by
    apply (List.perm_ext_iff_of_nodup (hQ.filter _) (hQ.erase _)).mpr
    intro e
    rw [List.mem_filter,hQ.mem_erase_iff]
    constructor
    · rintro ⟨he,hb⟩
      refine ⟨?_,he⟩
      intro heq
      subst e
      simp [bit] at htp
      simp [htp] at hb
    · rintro ⟨hne,he⟩
      refine ⟨he,?_⟩
      apply Bool.not_eq.mpr
      intro hx
      exact hne (hu e (mem_fanoStar.mp he).1 hx (mem_fanoStar.mp he).2)
  change (Q.filter (fun e => !e.testBit p.val)).length = 2
  rw [hperm.length_eq,List.length_erase_of_mem htQ,hQlen]

theorem fano_star_two_exclusions {F : List Mask} (D : ResidualFano F)
    {p q r : Label} (hp : p ∈ usedLabels F) (hq : q ∈ usedLabels F) (hr : r ∈ usedLabels F)
    (hpr : p ≠ r) (hqr : q ≠ r)
    (hn : ¬ ∃ e ∈ F, bit e p ∧ bit e q ∧ bit e r) :
    ((fanoStar F r).filter (fun e => !e.testBit p.val && !e.testBit q.val)).length = 1 := by
  obtain ⟨t,ht,htp,htr,htU⟩ := D.pair_line p hp r hr hpr
  obtain ⟨u,hu,huq,hur,huU⟩ := D.pair_line q hq r hr hqr
  have hne : t ≠ u := fun he => hn ⟨t,ht,htp,he.symm ▸ huq,htr⟩
  let R := fanoStar F r
  have hR : R.Nodup := D.nodup.filter _
  have hRlen : R.length = 3 := D.degree_three r hr
  have htR : t ∈ R := mem_fanoStar.mpr ⟨ht,htr⟩
  have huR : u ∈ R.erase t := hR.mem_erase_iff.mpr ⟨hne.symm,mem_fanoStar.mpr ⟨hu,hur⟩⟩
  have hperm : (R.filter (fun e => !e.testBit p.val && !e.testBit q.val)).Perm ((R.erase t).erase u) := by
    apply (List.perm_ext_iff_of_nodup (hR.filter _) ((hR.erase _).erase _)).mpr
    intro e
    rw [List.mem_filter,(hR.erase _).mem_erase_iff,hR.mem_erase_iff]
    constructor
    · rintro ⟨he,hb⟩
      have hb₁ := (Bool.and_eq_true_iff.mp hb).1
      have hb₂ := (Bool.and_eq_true_iff.mp hb).2
      have hp' : e ≠ t := by
        intro heq
        subst e
        simp [bit] at htp
        simp [htp] at hb₁
      have hq' : e ≠ u := by
        intro heq
        subst e
        simp [bit] at huq
        simp [huq] at hb₂
      exact ⟨hq',hp',he⟩
    · rintro ⟨hneU,hneT,he⟩
      obtain ⟨heF,her⟩ := mem_fanoStar.mp he
      refine ⟨he,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · apply Bool.not_eq.mpr
        intro hb
        exact hneT (htU e heF hb her)
      · apply Bool.not_eq.mpr
        intro hb
        exact hneU (huU e heF hb her)
  change (R.filter (fun e => !e.testBit p.val && !e.testBit q.val)).length = 1
  rw [hperm.length_eq,List.length_erase_of_mem huR,List.length_erase_of_mem htR,hRlen]

theorem noncollinear_fano_complement_line {F : List Mask} (D : ResidualFano F)
    {p q r : Label} (hp : p ∈ usedLabels F) (hq : q ∈ usedLabels F) (hr : r ∈ usedLabels F)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hn : ¬ ∃ e ∈ F, bit e p ∧ bit e q ∧ bit e r) :
    ∃ t ∈ F, ¬ bit t p ∧ ¬ bit t q ∧ ¬ bit t r := by
  let K := fanoStar F p ++ ((fanoStar F q).filter (fun e => !e.testBit p.val)) ++
    ((fanoStar F r).filter (fun e => !e.testBit p.val && !e.testBit q.val))
  have hK : K.length = 6 := by
    unfold K
    rw [List.length_append,List.length_append,fano_star_pair_exclusion D hp hq hpq,
      fano_star_two_exclusions D hp hq hr hpr hqr hn]
    exact congrArg (fun x => x+2+1) (D.degree_three p hp)
  classical
  by_cases hbad : ∃ t ∈ F, ¬ bit t p ∧ ¬ bit t q ∧ ¬ bit t r
  · exact hbad
  exfalso
  have hs : F ⊆ K := by
    intro e he
    by_cases h₁ : bit e p
    · exact List.mem_append_left _ (List.mem_append_left _ (mem_fanoStar.mpr ⟨he,h₁⟩))
    · have hd₁ : (!e.testBit p.val) = true := Bool.not_eq.mpr h₁
      by_cases h₂ : bit e q
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_filter.mpr ⟨mem_fanoStar.mpr ⟨he,h₂⟩,hd₁⟩))
      · have h₃ : bit e r := by
          by_cases hh : bit e r
          · exact hh
          · exact False.elim (hbad ⟨e,he,h₁,h₂,hh⟩)
        have hd₂ : (!e.testBit q.val) = true := Bool.not_eq.mpr h₂
        exact List.mem_append_right _ (List.mem_filter.mpr
          ⟨mem_fanoStar.mpr ⟨he,h₃⟩,Bool.and_eq_true_iff.mpr ⟨hd₁,hd₂⟩⟩)
  have hLen := D.nodup.length_le_of_subset hs
  rw [hK,D.length_eq] at hLen
  omega

#print axioms seven_residue_has_design
#print axioms noncollinear_fano_complement_line
end ShanDenseSemantics
