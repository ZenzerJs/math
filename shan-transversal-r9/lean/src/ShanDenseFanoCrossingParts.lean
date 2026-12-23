import ShanDenseFanoCrossingCapacity

namespace ShanDenseSemantics

def fanoCrossColor (F : List Mask) (e : Mask) : Label :=
  (fanoInside F e).headD 0

def fanoCrossEnds (F : List Mask) (e : Mask) : Label × Label :=
  ((fanoOutside F e).headD 0,(fanoOutside F e).getLastD 0)

theorem fanoCross_parts {H F : List Mask} {e : Mask} (htr : ∀ t ∈ H, triple t)
    (he : e ∈ fanoCrossing H F) :
    fanoInside F e = [fanoCrossColor F e] ∧
      fanoOutside F e = [(fanoCrossEnds F e).1,(fanoCrossEnds F e).2] := by
  have hm : e ∈ H ∧ (fanoInside F e).length = 1 := by
    obtain ⟨a,b⟩ := List.mem_filter.mp he
    exact ⟨a,beq_iff_eq.mp b⟩
  have ho := fano_mask_point_partition F e
  rw [hm.2,(htr e hm.1).2] at ho
  have hL : (fanoOutside F e).length = 2 := by omega
  constructor
  · obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hm.2
    simp [fanoCrossColor,hc]
  · rw [fanoCrossEnds]
    cases hU : fanoOutside F e with
    | nil => simp [hU] at hL
    | cons p A =>
        cases A with
        | nil => simp [hU] at hL
        | cons q B =>
            have hB : B = [] := by
              rw [hU,List.length_cons,List.length_cons] at hL
              exact List.length_eq_zero_iff.mp (by omega)
            subst B
            simp

theorem fanoCross_color_mem {H F : List Mask} {e : Mask} (htr : ∀ t ∈ H, triple t)
    (he : e ∈ fanoCrossing H F) : fanoCrossColor F e ∈ usedLabels F := by
  have hi := (fanoCross_parts htr he).1
  have hm : fanoCrossColor F e ∈ fanoInside F e := hi.symm ▸ List.mem_cons_self
  exact List.contains_iff_mem.mp (List.mem_filter.mp hm).2

theorem fanoCross_ends_sorted {H F : List Mask} {e : Mask} (htr : ∀ t ∈ H, triple t)
    (he : e ∈ fanoCrossing H F) :
    (fanoCrossEnds F e).1 ∈ fanoOutsideLabels F ∧ (fanoCrossEnds F e).2 ∈ fanoOutsideLabels F ∧
    (fanoCrossEnds F e).1.val < (fanoCrossEnds F e).2.val := by
  have h₁ := (fanoCross_parts htr he).2
  have h₂ := fanoOut_sorted F e
  rw [h₁] at h₂
  have hp : (fanoCrossEnds F e).1 ∈ fanoOutside F e := by rw [h₁]; simp
  have hq : (fanoCrossEnds F e).2 ∈ fanoOutside F e := by rw [h₁]; simp
  exact ⟨fanoOutsideLabels_mem.mpr (fanoOutside_mem.mp hp).2,
    fanoOutsideLabels_mem.mpr (fanoOutside_mem.mp hq).2, (List.pairwise_cons.mp h₂).1 _ (by simp)⟩

theorem crossing_label_cases {H F : List Mask} {e : Mask} (htr : ∀ t ∈ H, triple t)
    (he : e ∈ fanoCrossing H F) {p : Label} :
    bit e p ↔ p = fanoCrossColor F e ∨ p = (fanoCrossEnds F e).1 ∨ p = (fanoCrossEnds F e).2 := by
  obtain ⟨hi,ho⟩ := fanoCross_parts htr he
  constructor
  · intro hb
    by_cases hp : p ∈ usedLabels F
    · have hmem : p ∈ fanoInside F e := List.mem_filter.mpr ⟨mem_support.mpr hb,List.contains_iff_mem.mpr hp⟩
      rw [hi,List.mem_singleton] at hmem
      exact .inl hmem
    · have hmem : p ∈ fanoOutside F e := fanoOutside_mem.mpr ⟨hb,hp⟩
      rw [ho] at hmem
      exact .inr (by simpa using hmem)
  · intro h
    rcases h with rfl | h
    · exact mem_support.mp (List.mem_filter.mp (hi.symm ▸ List.mem_cons_self)).1
    · have hm : p ∈ fanoOutside F e := by rw [ho]; simpa using h
      exact (fanoOutside_mem.mp hm).1

theorem crossing_all_colors_used {H F : List Mask} (D : ResidualFano F) (hFH : F ⊆ H)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hMin : MinDegree H)
    {p : Label} (hp : p ∈ usedLabels F) :
    ∃ e ∈ fanoCrossing H F, fanoCrossColor F e = p := by
  classical
  by_cases hex : ∃ e ∈ fanoCrossing H F, fanoCrossColor F e = p
  · exact hex
  exfalso
  have hs : fanoStar H p ⊆ fanoStar F p := by
    intro e he
    obtain ⟨heH,hpE⟩ := mem_fanoStar.mp he
    by_cases heF : e ∈ F
    · exact mem_fanoStar.mpr ⟨heF,hpE⟩
    · have hh := fanoInside_bound D hFH hl heH heF
      have hpI : p ∈ fanoInside F e := List.mem_filter.mpr ⟨mem_support.mpr hpE,List.contains_iff_mem.mpr hp⟩
      have hpos := List.length_pos_of_mem hpI
      have hCr : e ∈ fanoCrossing H F := List.mem_filter.mpr ⟨heH,beq_iff_eq.mpr (by omega)⟩
      rw [(fanoCross_parts htr hCr).1,List.mem_singleton] at hpI
      exact False.elim (hex ⟨e,hCr,hpI.symm⟩)
  have hn : (fanoStar H p).Nodup := hN.filter _
  have hle := hn.length_le_of_subset hs
  change labelDegree H p ≤ labelDegree F p at hle
  rw [D.degree_three p hp] at hle
  have hd : 4 ≤ labelDegree H p := hMin p
  omega

#print axioms crossing_label_cases
#print axioms crossing_all_colors_used
end ShanDenseSemantics
