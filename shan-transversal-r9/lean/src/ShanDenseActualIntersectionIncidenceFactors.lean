import ShanDenseTripleIncidenceOrientations

namespace ShanDenseSemantics.ExactMoment.IncidenceMoment

def intersectionDegree (F : List Mask) (a : Mask) : Nat :=
  F.countP (intersectionEdgeB a)

private def bitWeight (b : Bool) : Nat :=
  if b then 1 else 0

private def impactAB (a b _ : Mask) : Nat := bitWeight (intersectionEdgeB a b)
private def impactAC (a _ c : Mask) : Nat := bitWeight (intersectionEdgeB a c)
private def impactBC (_ b c : Mask) : Nat := bitWeight (intersectionEdgeB b c)
private def centerA (a b c : Mask) : Nat :=
  bitWeight (intersectionEdgeB a b && intersectionEdgeB a c)
private def centerB (a b c : Mask) : Nat :=
  bitWeight (intersectionEdgeB a b && intersectionEdgeB b c)
private def centerC (a b c : Mask) : Nat :=
  bitWeight (intersectionEdgeB a c && intersectionEdgeB b c)

private def allEdgeWeight (a b c : Mask) : Nat := edgesOnTriple (a,b,c)
private def allWedgeWeight (a b c : Mask) : Nat := wedgesOnTriple (a,b,c)

private theorem allEdgeWeight_swap12 (a b c : Mask) :
    allEdgeWeight b a c = allEdgeWeight a b c := by
  simp only [allEdgeWeight,edgesOnTriple,intersectionEdgeB_symm b a]
  omega

private theorem allEdgeWeight_swap23 (a b c : Mask) :
    allEdgeWeight a c b = allEdgeWeight a b c := by
  simp only [allEdgeWeight,edgesOnTriple,intersectionEdgeB_symm c b]
  omega

private theorem allWedgeWeight_swap12 (a b c : Mask) :
    allWedgeWeight b a c = allWedgeWeight a b c := by
  simp only [allWedgeWeight,wedgesOnTriple,intersectionEdgeB_symm b a,
    Bool.and_comm (intersectionEdgeB b c) (intersectionEdgeB a c)]
  omega

private theorem allWedgeWeight_swap23 (a b c : Mask) :
    allWedgeWeight a c b = allWedgeWeight a b c := by
  simp only [allWedgeWeight,wedgesOnTriple,intersectionEdgeB_symm c b,
    Bool.and_comm (intersectionEdgeB a c) (intersectionEdgeB a b)]
  omega

private theorem ordered_edge_weight_factor (F : List Mask) :
    tripleSum F (orderedWeight allEdgeWeight) =
      3*tripleSum F (orderedWeight impactAB) := by
  have hAC : tripleSum F (orderedWeight impactAC) = tripleSum F (orderedWeight impactAB) := by
    calc
      _ = tripleSum F (fun a b c => orderedWeight impactAB a c b) := by
        apply tripleSum_congr
        intro a ha b hb c hc
        simp [orderedWeight,impactAB,impactAC,ne_comm,and_left_comm]
      _ = _ := tripleSum_swap23 F (orderedWeight impactAB)
  have hBC : tripleSum F (orderedWeight impactBC) = tripleSum F (orderedWeight impactAC) := by
    calc
      _ = tripleSum F (fun a b c => orderedWeight impactAC b a c) := by
        apply tripleSum_congr
        intro a ha b hb c hc
        simp [orderedWeight,impactAC,impactBC,ne_comm,and_comm]
      _ = _ := tripleSum_swap12 F (orderedWeight impactAC)
  have ht : tripleSum F (orderedWeight allEdgeWeight) =
      tripleSum F (fun a b c => orderedWeight impactAB a b c +
        orderedWeight impactAC a b c + orderedWeight impactBC a b c) := by
    apply tripleSum_congr
    intro a ha b hb c hc
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [orderedWeight,ite_eq_left h] <;> rfl
    · simp [orderedWeight,h]
  rw [ht,tripleSum_add,tripleSum_add,hBC,hAC]
  omega

private theorem ordered_wedge_weight_factor (F : List Mask) :
    tripleSum F (orderedWeight allWedgeWeight) =
      3*tripleSum F (orderedWeight centerA) := by
  have hB : tripleSum F (orderedWeight centerB) = tripleSum F (orderedWeight centerA) := by
    calc
      _ = tripleSum F (fun a b c => orderedWeight centerA b a c) := by
        apply tripleSum_congr
        intro a ha b hb c hc
        simp [orderedWeight,centerA,centerB,intersectionEdgeB_symm b a,
          ne_comm,and_comm]
      _ = _ := tripleSum_swap12 F (orderedWeight centerA)
  have hC : tripleSum F (orderedWeight centerC) = tripleSum F (orderedWeight centerB) := by
    calc
      _ = tripleSum F (fun a b c => orderedWeight centerB a c b) := by
        apply tripleSum_congr
        intro a ha b hb c hc
        simp [orderedWeight,centerB,centerC,intersectionEdgeB_symm c b,
          ne_comm,and_left_comm]
      _ = _ := tripleSum_swap23 F (orderedWeight centerB)
  have ht : tripleSum F (orderedWeight allWedgeWeight) =
      tripleSum F (fun a b c => orderedWeight centerA a b c +
        orderedWeight centerB a b c + orderedWeight centerC a b c) := by
    apply tripleSum_congr
    intro a ha b hb c hc
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [orderedWeight,ite_eq_left h] <;> rfl
    · simp [orderedWeight,h]
  rw [ht,tripleSum_add,tripleSum_add,hC,hB]
  omega

private theorem sum_zero_nat {α : Type} (L : List α) :
    (L.map (fun _ => (0 : Nat))).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem without_two_count {F : List Mask} {a b : Mask}
    (hN : F.Nodup) (ha : a ∈ F) (hb : b ∈ F) (hn : a ≠ b) :
    (F.filter (fun c => decide (c ≠ a ∧ c ≠ b))).length = F.length - 2 := by
  have hN' : (F.erase a).Nodup := by
    rw [hN.erase_eq_filter]
    exact hN.filter _
  have hb' : b ∈ F.erase a := hN.mem_erase_iff.mpr ⟨Ne.symm hn,hb⟩
  have he : (F.erase a).erase b = F.filter (fun c => decide (c ≠ a ∧ c ≠ b)) := by
    rw [hN'.erase_eq_filter,hN.erase_eq_filter,List.filter_filter]
    apply List.filter_congr
    intro c hc
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hca,hcb]
  rw [← he,List.length_erase_of_mem hb',List.length_erase_of_mem ha]
  omega

private theorem degree_except_neighbor {F : List Mask} {a b : Mask}
    (hN : F.Nodup) (hb : b ∈ F) (h : intersectionEdgeB a b = true) :
    (F.filter (fun c => intersectionEdgeB a c && decide (c ≠ b))).length =
      intersectionDegree F a - 1 := by
  let N := F.filter (intersectionEdgeB a)
  have hNN : N.Nodup := hN.filter _
  have hbN : b ∈ N := List.mem_filter.mpr ⟨hb,h⟩
  have he : N.erase b = F.filter (fun c => intersectionEdgeB a c && decide (c ≠ b)) := by
    rw [hNN.erase_eq_filter]
    change (F.filter (intersectionEdgeB a)).filter (fun c => c != b) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro c hc
    by_cases he : c=b <;> simp [he,Bool.and_comm]
  rw [← he,List.length_erase_of_mem hbN]
  simp [N,intersectionDegree,List.countP_eq_length_filter]

private theorem edge_thirds {F : List Mask} {a b : Mask}
    (hN : F.Nodup) (ha : a ∈ F) (hb : b ∈ F) :
    (F.map (fun c => orderedWeight impactAB a b c)).sum =
      if intersectionEdgeB a b then F.length - 2 else 0 := by
  by_cases h : intersectionEdgeB a b = true
  · have hne := (intersectionEdgeB_eq_true.mp h).1
    have hm : F.map (fun c => orderedWeight impactAB a b c) =
        F.map (fun c => if decide (c ≠ a ∧ c ≠ b) then (1 : Nat) else 0) := by
      apply List.map_congr_left
      intro c hc
      simp [orderedWeight,impactAB,bitWeight,h,hne,ne_comm]
    rw [hm,sum_weighted_bools,Nat.one_mul,List.countP_eq_length_filter,
      without_two_count hN ha hb hne]
    simp [h]
  · have hf : intersectionEdgeB a b = false := Bool.eq_false_iff.mpr h
    simp [orderedWeight,impactAB,bitWeight,hf,sum_zero_nat]

private theorem wedge_thirds {F : List Mask} {a b : Mask}
    (hN : F.Nodup) (hb : b ∈ F) :
    (F.map (fun c => orderedWeight centerA a b c)).sum =
      if intersectionEdgeB a b then intersectionDegree F a - 1 else 0 := by
  by_cases h : intersectionEdgeB a b = true
  · have hne := (intersectionEdgeB_eq_true.mp h).1
    have hm : F.map (fun c => orderedWeight centerA a b c) =
        F.map (fun c => if intersectionEdgeB a c && decide (c ≠ b) then (1 : Nat) else 0) := by
      apply List.map_congr_left
      intro c hc
      by_cases ha : intersectionEdgeB a c = true
      · have hac := (intersectionEdgeB_eq_true.mp ha).1
        simp [orderedWeight,centerA,bitWeight,h,ha,hne,hac,ne_comm]
      · have hf : intersectionEdgeB a c = false := Bool.eq_false_iff.mpr ha
        simp [orderedWeight,centerA,bitWeight,h,hf]
    rw [hm,sum_weighted_bools,Nat.one_mul,List.countP_eq_length_filter,degree_except_neighbor hN hb h]
    simp [h]
  · have hf : intersectionEdgeB a b = false := Bool.eq_false_iff.mpr h
    simp [orderedWeight,centerA,bitWeight,hf,sum_zero_nat]

private theorem ordered_edges_count (F : List Mask) (hN : F.Nodup) :
    tripleSum F (orderedWeight impactAB) =
      (F.length - 2) * (F.map (intersectionDegree F)).sum := by
  unfold tripleSum
  have hm : F.map (fun a => (F.map (fun b => (F.map (fun c =>
        orderedWeight impactAB a b c)).sum)).sum) =
      F.map (fun a => (F.length - 2) * intersectionDegree F a) := by
    apply List.map_congr_left
    intro a ha
    have hh : F.map (fun b => (F.map (fun c => orderedWeight impactAB a b c)).sum) =
        F.map (fun b => if intersectionEdgeB a b then F.length - 2 else 0) :=
      List.map_congr_left (fun b hb => edge_thirds hN ha hb)
    rw [hh,sum_weighted_bools]
    rfl
  rw [hm,sum_map_mul_nat_moment]

private theorem ordered_wedges_count (F : List Mask) (hN : F.Nodup) :
    tripleSum F (orderedWeight centerA) =
      (F.map (fun a => (intersectionDegree F a) * (intersectionDegree F a - 1))).sum := by
  unfold tripleSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hh : F.map (fun b => (F.map (fun c => orderedWeight centerA a b c)).sum) =
      F.map (fun b => if intersectionEdgeB a b then intersectionDegree F a - 1 else 0) :=
    List.map_congr_left (fun b hb => wedge_thirds hN hb)
  rw [hh,sum_weighted_bools]
  exact Nat.mul_comm _ _

/-- Edge-incidence factor in exact ordered form. The degree sum counts every
    graph edge twice; no division or truncating subtraction is used on it. -/
theorem intersectionTripleEdgeIncidences_double (F : List Mask) (hN : F.Nodup) :
    2 * intersectionTripleEdgeIncidences F =
      (F.length - 2) * (F.map (intersectionDegree F)).sum := by
  have h6 := ordered_sum_eq_six_increasing F allEdgeWeight
      allEdgeWeight_swap12 allEdgeWeight_swap23
  change tripleSum F (orderedWeight allEdgeWeight) =
    6 * intersectionTripleEdgeIncidences F at h6
  rw [ordered_edge_weight_factor,ordered_edges_count F hN] at h6
  omega

/-- Wedge-incidence factor in exact ordered form. The term d(d-1) counts
    the two possible orders of each pair of distinct neighbors. -/
theorem intersectionTripleWedgeIncidences_double (F : List Mask) (hN : F.Nodup) :
    2 * intersectionTripleWedgeIncidences F =
      (F.map (fun a => intersectionDegree F a * (intersectionDegree F a - 1))).sum := by
  have h6 := ordered_sum_eq_six_increasing F allWedgeWeight
      allWedgeWeight_swap12 allWedgeWeight_swap23
  change tripleSum F (orderedWeight allWedgeWeight) =
    6 * intersectionTripleWedgeIncidences F at h6
  rw [ordered_wedge_weight_factor,ordered_wedges_count F hN] at h6
  omega

/-- The increasing orientation of the finite intersection edge set. -/
def intersectionPairs (F : List Mask) : List (Mask × Mask) :=
  F.flatMap fun a => (F.filter (fun b => decide (a < b) && intersectionEdgeB a b)).map
    (fun b => (a,b))

private theorem degree_orientation_split (a b : Nat) :
    bitWeight (intersectionEdgeB a b) =
      bitWeight (decide (a < b) && intersectionEdgeB a b) +
        bitWeight (decide (b < a) && intersectionEdgeB a b) := by
  rcases Nat.lt_trichotomy a b with h | he | h
  · have h' : ¬ b < a := by omega
    simp [h,h',bitWeight]
  · subst b
    simp [intersectionEdgeB_irrefl,bitWeight]
  · have h' : ¬ a < b := by omega
    simp [h,h',bitWeight]

theorem intersectionDegree_sum_eq_twice_pairs (F : List Mask) :
    (F.map (intersectionDegree F)).sum = 2 * (intersectionPairs F).length := by
  let f : Mask → Mask → Bool := fun a b => decide (a < b) && intersectionEdgeB a b
  let g : Mask → Mask → Bool := fun a b => decide (b < a) && intersectionEdgeB a b
  have hsplit (a : Mask) : intersectionDegree F a = F.countP (f a) + F.countP (g a) := by
    have hl : (F.map (fun b => bitWeight (intersectionEdgeB a b))).sum =
        (F.map (fun b => bitWeight (f a b) + bitWeight (g a b))).sum :=
      congrArg List.sum (List.map_congr_left (fun b _ => degree_orientation_split a b))
    simpa only [bitWeight,sum_map_add_nat_moment,sum_weighted_bools,Nat.one_mul,
      intersectionDegree] using hl
  have hreverse : (F.map (fun a => F.countP (g a))).sum =
      (F.map (fun a => F.countP (f a))).sum := by
    rw [countP_transpose]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    congr 1
    funext b
    simp [f,g,intersectionEdgeB_symm b a]
  have hf : (F.map (fun a => F.countP (f a))).sum = (intersectionPairs F).length := by
    simp [f,intersectionPairs,List.length_flatMap,List.countP_eq_length_filter]
  have hm : F.map (intersectionDegree F) =
      F.map (fun a => F.countP (f a) + F.countP (g a)) :=
    List.map_congr_left (fun a _ => hsplit a)
  rw [hm,sum_map_add_nat_moment,hreverse,hf]
  omega

theorem intersectionTripleEdgeIncidences_eq_pairs (F : List Mask) (hN : F.Nodup) :
    intersectionTripleEdgeIncidences F = (F.length - 2) * (intersectionPairs F).length := by
  have h := intersectionTripleEdgeIncidences_double F hN
  rw [intersectionDegree_sum_eq_twice_pairs] at h
  have he : (F.length - 2) * (2 * (intersectionPairs F).length) =
      2 * ((F.length - 2) * (intersectionPairs F).length) := by ac_rfl
  rw [he] at h
  omega

/-- The complement identity after factoring both triple incidences.
    The remaining triangle counts have not yet been translated to label graphs. -/
theorem actual_intersection_complement_factored (F : List Mask) (hN : F.Nodup) :
    2 * ((unorderedDisjointTriples F).length : Int) =
      2 * ((increasingEdgeTriples F).length : Int)
        - 2 * (((F.length - 2) * (intersectionPairs F).length : Nat) : Int)
        + ((F.map (fun a => intersectionDegree F a * (intersectionDegree F a - 1))).sum : Int)
        - 2 * ((intersectionTriangles F).length : Int) := by
  have h := actual_intersection_complement_triangle_identity F
  have hw := intersectionTripleWedgeIncidences_double F hN
  rw [intersectionTripleEdgeIncidences_eq_pairs F hN] at h
  omega

#print axioms actual_intersection_complement_factored

#print axioms intersectionDegree_sum_eq_twice_pairs
#print axioms intersectionTripleEdgeIncidences_eq_pairs

#print axioms intersectionTripleEdgeIncidences_double
#print axioms intersectionTripleWedgeIncidences_double
end ShanDenseSemantics.ExactMoment.IncidenceMoment

