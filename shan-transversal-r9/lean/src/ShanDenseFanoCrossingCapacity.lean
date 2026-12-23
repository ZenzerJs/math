import ShanDenseResidualFanoDesign
import ShanDenseTriangleCorrections

namespace ShanDenseSemantics

def fanoOutsideLabels (F : List Mask) : List Label :=
  (List.finRange 14).filter (fun p => !(usedLabels F).contains p)

def fanoInside (F : List Mask) (e : Mask) : List Label :=
  (support e).filter (fun p => (usedLabels F).contains p)

def fanoOutside (F : List Mask) (e : Mask) : List Label :=
  (support e).filter (fun p => !(usedLabels F).contains p)

def fanoCrossing (H F : List Mask) : List Mask :=
  H.filter (fun e => (fanoInside F e).length == 1)

def fanoExterior (H F : List Mask) : List Mask :=
  H.filter (fun e => (fanoInside F e).length == 0)

theorem fanoOutsideLabels_len {F : List Mask} (D : ResidualFano F) :
    (fanoOutsideLabels F).length = 7 := by
  let V := List.finRange 14
  have hv := List.length_eq_countP_add_countP (fun p => (usedLabels F).contains p) (l := V)
  have h₁ : (V.filter (fun p => (usedLabels F).contains p)).Perm (usedLabels F) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 14).filter _)
      ((List.nodup_finRange 14).filter _)).mpr
    intro p
    change p ∈ V.filter (fun p => (usedLabels F).contains p) ↔ p ∈ usedLabels F
    simp [V,List.mem_finRange]
  have hL := h₁.length_eq.trans D.labels_eq
  simp only [List.countP_eq_length_filter] at hv
  have hV : V.length = 14 := List.length_finRange
  have heq : (V.filter (fun p => decide (¬ (usedLabels F).contains p = true))).length =
      (fanoOutsideLabels F).length := rfl
  rw [heq,hL,hV] at hv
  omega

theorem fanoOutsideLabels_mem {F : List Mask} {p : Label} :
    p ∈ fanoOutsideLabels F ↔ p ∉ usedLabels F := by
  simp [fanoOutsideLabels,List.mem_finRange]

theorem fano_mask_point_partition (F : List Mask) (e : Mask) :
    (fanoInside F e).length + (fanoOutside F e).length = (support e).length := by
  let g := fun p : Label => (usedLabels F).contains p
  have h := List.length_eq_countP_add_countP g (l := support e)
  simp only [List.countP_eq_length_filter] at h
  have he : (support e).filter (fun p => decide (¬ g p = true)) = fanoOutside F e := by
    unfold fanoOutside
    apply List.filter_congr
    intro p _
    change decide (¬ g p = true) = !g p
    cases g p <;> rfl
  rw [he] at h
  exact h.symm

theorem fanoInside_bound {H F : List Mask} (D : ResidualFano F) (hFH : F ⊆ H)
    (hl : Linear H) {e : Mask} (he : e ∈ H) (heF : e ∉ F) :
    (fanoInside F e).length ≤ 1 := by
  apply nodup_length_le_one_of_equal (((List.nodup_finRange 14).filter _).filter _)
  intro p hp q hq
  by_cases h : p = q
  · exact h
  obtain ⟨hpE,hpF⟩ := List.mem_filter.mp hp
  obtain ⟨hqE,hqF⟩ := List.mem_filter.mp hq
  have hp' : p ∈ usedLabels F := List.contains_iff_mem.mp hpF
  have hq' : q ∈ usedLabels F := List.contains_iff_mem.mp hqF
  obtain ⟨t,ht,htp,htq,_⟩ := D.pair_line p hp' q hq' h
  have het := coincident_centred_edges_unique hl h he (hFH ht)
    (mem_support.mp hpE) htp (mem_support.mp hqE) htq
  exact False.elim (heF (het.symm ▸ ht))

theorem fanoInside_full {F : List Mask} (D : ResidualFano F) {e : Mask} (he : e ∈ F) :
    (fanoInside F e).length = 3 := by
  have heq : (support e).filter (fun p => (usedLabels F).contains p) = support e := by
    apply List.filter_eq_self.mpr
    intro p hp
    exact List.contains_iff_mem.mpr (mem_usedLabels.mpr ⟨e,he,mem_support.mp hp⟩)
  exact (congrArg List.length heq).trans (D.triples e he).2

theorem fano_cross_exterior_partition {H F : List Mask} (D : ResidualFano F)
    (hFH : F ⊆ H) (hl : Linear H) (hN : H.Nodup) :
    F.length + (fanoCrossing H F).length + (fanoExterior H F).length = H.length := by
  let A := fanoCrossing H F
  let B := fanoExterior H F
  have hAF : ∀ e ∈ A, e ∉ F := by
    intro e he hF
    have h := fanoInside_full D hF
    obtain ⟨_,h'⟩ := List.mem_filter.mp he
    have hh := beq_iff_eq.mp h'
    omega
  have hBF : ∀ e ∈ B, e ∉ F := by
    intro e he hF
    have h := fanoInside_full D hF
    obtain ⟨_,h'⟩ := List.mem_filter.mp he
    have hh := beq_iff_eq.mp h'
    omega
  have hAB : ∀ e ∈ A, e ∉ B := by
    intro e he hb
    have h := beq_iff_eq.mp (List.mem_filter.mp he).2
    have h' := beq_iff_eq.mp (List.mem_filter.mp hb).2
    omega
  have nFA : (F ++ A).Nodup := no_dup_append_of_neq D.nodup (hN.filter _) (fun e he f hf heq => by
    subst f
    exact hAF e hf he)
  have nFAB : (F ++ A ++ B).Nodup := no_dup_append_of_neq nFA (hN.filter _) (fun e he f hf heq => by
    subst f
    rcases List.mem_append.mp he with h₁ | h₂
    · exact hBF e hf h₁
    · exact hAB e h₂ hf)
  have hp : (F ++ A ++ B).Perm H := by
    apply (List.perm_ext_iff_of_nodup nFAB hN).mpr
    intro e
    simp only [List.mem_append]
    constructor
    · rintro ((he | he) | he)
      · exact hFH he
      · exact (List.mem_filter.mp he).1
      · exact (List.mem_filter.mp he).1
    · intro he
      by_cases hF : e ∈ F
      · exact .inl (.inl hF)
      have hle := fanoInside_bound D hFH hl he hF
      by_cases hC : (fanoInside F e).length = 1
      · exact .inl (.inr (List.mem_filter.mpr ⟨he,beq_iff_eq.mpr hC⟩))
      · exact .inr (List.mem_filter.mpr ⟨he,beq_iff_eq.mpr (by omega)⟩)
  have hlen := hp.length_eq
  simpa [A,B,Nat.add_assoc] using hlen

theorem fanoOut_sorted (F : List Mask) (e : Mask) :
    (fanoOutside F e).Pairwise (fun x y : Label => x.val < y.val) := by
  have h : (List.finRange 14).Pairwise (fun x y : Label => x.val < y.val) := by decide +kernel
  exact (h.filter _).filter _

theorem fanoOutsideLabels_sorted (F : List Mask) :
    (fanoOutsideLabels F).Pairwise (fun x y : Label => x.val < y.val) := by
  have h : (List.finRange 14).Pairwise (fun x y : Label => x.val < y.val) := by decide +kernel
  exact h.filter _

theorem fanoOutside_mem {F : List Mask} {e : Mask} {p : Label} :
    p ∈ fanoOutside F e ↔ bit e p ∧ p ∉ usedLabels F := by
  simp [fanoOutside,mem_support]

theorem fano_outside_pairs_injective {H : List Mask} (hl : Linear H) {F : List Mask}
    {e f : Mask} (he : e ∈ H) (hf : f ∈ H) {p q : Label}
    (hpe : (p,q) ∈ pairKeys (fanoOutside F e)) (hpf : (p,q) ∈ pairKeys (fanoOutside F f)) :
    e = f := by
  obtain ⟨hp,hq,hlt⟩ := (mem_pairKeys_sorted (fanoOut_sorted F e)).mp hpe
  obtain ⟨hp',hq',_⟩ := (mem_pairKeys_sorted (fanoOut_sorted F f)).mp hpf
  have hpq : p ≠ q := by intro h; subst q; exact Nat.lt_irrefl _ hlt
  exact coincident_centred_edges_unique hl hpq he hf (fanoOutside_mem.mp hp).1
    (fanoOutside_mem.mp hp').1 (fanoOutside_mem.mp hq).1 (fanoOutside_mem.mp hq').1

theorem fano_outside_pair_family_nodup {H E : List Mask} (hl : Linear H)
    (hsub : E ⊆ H) (hn : E.Nodup) (F : List Mask) :
    (E.flatMap (fun e => pairKeys (fanoOutside F e))).Nodup := by
  induction E with
  | nil => simp
  | cons e E ih =>
      obtain ⟨heE,hEn⟩ := List.nodup_cons.mp hn
      apply no_dup_append_of_neq (pairKeys_nodup (fanoOut_sorted F e))
        (ih (fun t ht => hsub (List.mem_cons_of_mem _ ht)) hEn)
      intro p hp q hq heq
      subst q
      obtain ⟨f,hf,hfp⟩ := List.mem_flatMap.mp hq
      cases p with
      | mk p q =>
          have hh := fano_outside_pairs_injective hl (hsub (by simp)) (hsub (List.mem_cons_of_mem _ hf)) hp hfp
          exact heE (hh.symm ▸ hf)

theorem fano_pair_capacity {H F : List Mask} (D : ResidualFano F)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) :
    (fanoCrossing H F).length + 3*(fanoExterior H F).length ≤ 21 := by
  let A := fanoCrossing H F
  let B := fanoExterior H F
  let fn := fun e : Mask => pairKeys (fanoOutside F e)
  have hAB : ∀ e ∈ A, e ∉ B := by
    intro e ha hb
    have h₁ := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have h₂ := beq_iff_eq.mp (List.mem_filter.mp hb).2
    omega
  have hn : (A ++ B).Nodup := no_dup_append_of_neq (hN.filter _) (hN.filter _) (fun e ha f hb heq => by
    subst f
    exact hAB e ha hb)
  have hs : A ++ B ⊆ H := fun e he => (List.mem_append.mp he).elim
    (fun hh => (List.mem_filter.mp hh).1) (fun hh => (List.mem_filter.mp hh).1)
  have hObs := fano_outside_pair_family_nodup hl hs hn F
  have hsub : ((A ++ B).flatMap fn) ⊆ pairKeys (fanoOutsideLabels F) := by
    intro z hz
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hz
    rcases z with ⟨p,q⟩
    obtain ⟨hp,hq,hlt⟩ := (mem_pairKeys_sorted (fanoOut_sorted F e)).mp he
    exact (mem_pairKeys_sorted (fanoOutsideLabels_sorted F)).mpr
      ⟨fanoOutsideLabels_mem.mpr (fanoOutside_mem.mp hp).2,
        fanoOutsideLabels_mem.mpr (fanoOutside_mem.mp hq).2,hlt⟩
  have hc := hObs.length_le_of_subset hsub
  change ((A ++ B).flatMap fn).length ≤ _ at hc
  rw [List.flatMap_append,List.length_append,List.length_flatMap,List.length_flatMap,
    pairKeys_length,fanoOutsideLabels_len D] at hc
  have hA : (A.map (fun a => (fn a).length)).sum = 1*A.length := by
    apply sum_map_constant_nat
    intro e he
    have h₁ := beq_iff_eq.mp (List.mem_filter.mp he).2
    have h₂ := fano_mask_point_partition F e
    have hetr := (htr e (List.mem_filter.mp he).1).2
    have hOut : (fanoOutside F e).length = 2 := by omega
    change (pairKeys (fanoOutside F e)).length = 1
    rw [pairKeys_length,hOut]
    rfl
  have hB : (B.map (fun b => (fn b).length)).sum = 3*B.length := by
    apply sum_map_constant_nat
    intro e he
    have h₁ := beq_iff_eq.mp (List.mem_filter.mp he).2
    have h₂ := fano_mask_point_partition F e
    have hetr := (htr e (List.mem_filter.mp he).1).2
    have hOut : (fanoOutside F e).length = 3 := by omega
    change (pairKeys (fanoOutside F e)).length = 3
    rw [pairKeys_length,hOut]
    rfl
  rw [hA,hB,Nat.one_mul] at hc
  exact hc

theorem fano_15cross_min {H F : List Mask} (D : ResidualFano F)
    (hFH : F ⊆ H) (htr : ∀ t ∈ H, triple t) (hl : Linear H)
    (hN : H.Nodup) (hm : 24 ≤ H.length) :
    15 ≤ (fanoCrossing H F).length ∧ (fanoExterior H F).length ≤ 2 := by
  have hP := fano_cross_exterior_partition D hFH hl hN
  have hC := fano_pair_capacity D htr hl hN
  rw [D.length_eq] at hP
  omega

#print axioms fano_cross_exterior_partition
#print axioms fano_pair_capacity
#print axioms fano_15cross_min
end ShanDenseSemantics
