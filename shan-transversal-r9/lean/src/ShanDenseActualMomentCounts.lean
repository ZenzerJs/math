import ShanDenseUsedLeaveDegreeConsequences
import ShanDenseLeaveEnergyTransport

namespace ShanDenseSemantics.ExactMoment.ActualAssembly

open IncidenceMoment LabelComplement TriangleDecomposition

/-- Integer degree-cube sum in the root scalar identity's convention. -/
def degreeCubeSumInt (F : List Mask) : Int :=
  ((List.finRange 14).map (fun p => (labelDegree F p : Int)^3)).sum

private theorem nat_sum_cast {α : Type} (L : List α) (f : α → Nat) :
    ((L.map f).sum : Int) = (L.map (fun p => (f p : Int))).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [Int.natCast_add,ih]

private theorem sum_flatMap_nat {α : Type} (L : List α) (g : α → List Nat) :
    (L.flatMap g).sum = (L.map (fun x => (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem increasing_triples_count_six {F : List Mask} (hN : F.Nodup) :
    6 * (increasingEdgeTriples F).length = F.length * (F.length-1) * (F.length-2) := by
  have h := ordered_sum_eq_six_increasing F (fun _ _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hl : tripleSum F (orderedWeight (fun _ _ _ => 1)) = (orderedDistinctTriples F).length := by
    unfold tripleSum orderedWeight orderedDistinctTriples cartTriple
    simp only [List.filter_flatMap,List.filter_map,List.length_flatMap,List.length_map,
      Function.comp_def,distinctTripleB]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    simpa only [decide_eq_true_eq,Nat.one_mul,List.countP_eq_length_filter] using
      (sum_weighted_bools F (fun c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)) 1)
  have hr : ((increasingEdgeTriples F).map (fun (_ : EdgeTriple) => (1 : Nat))).sum =
      (increasingEdgeTriples F).length := by
    simpa only [Nat.one_mul] using
      (sum_map_constant_nat (V:=increasingEdgeTriples F) (k:=1) (fun _ _ => rfl))
  rw [hl,hr,orderedDistinctTriples_length F hN] at h
  exact h.symm

theorem all_triples_int {F : List Mask} (hN : F.Nodup) (hm : 2 ≤ F.length) :
    6 * ((increasingEdgeTriples F).length : Int) =
      (F.length : Int)^3 - 3*(F.length : Int)^2 + 2*(F.length : Int) := by
  have hn : 1 ≤ F.length := by omega
  have h := congrArg (fun n : Nat => (n : Int)) (increasing_triples_count_six hN)
  simp only [Int.natCast_mul,Int.ofNat_sub hn,Int.ofNat_sub hm] at h
  calc
    _ = (F.length : Int) * ((F.length : Int) - 1) * ((F.length : Int) - 2) := h
    _ = _ := by grind

private theorem pair_neighbor_partition {F : List Mask} (hN : F.Nodup)
    {a : Mask} (ha : a ∈ F) (hta : triple a) :
    intersectionDegree F a + F.countP (disjointB a) = F.length - 1 := by
  have hs : disjointB a a = false := Bool.eq_false_iff.mpr (fun h =>
    not_disjoint_self (triple_nonzero hta) (disjointB_eq_true.mp h))
  have hi : intersectionDegree F a = (F.erase a).countP (fun b => !disjointB a b) := by
    unfold intersectionDegree
    rw [hN.erase_eq_filter,List.countP_filter]
    congr 1
    funext b
    by_cases he : b=a
    · subst b; simp [intersectionEdgeB]
    · simp [intersectionEdgeB,he,Ne.symm he]
  have hd : F.countP (disjointB a) = (F.erase a).countP (disjointB a) := by
    rw [hN.erase_eq_filter,List.countP_filter]
    congr 1
    funext b
    by_cases he : b=a
    · subst b; simp [hs]
    · simp [he]
  have complement (L : List Mask) : L.countP (fun b => !disjointB a b) +
      L.countP (disjointB a) = L.length := by
    induction L with
    | nil => rfl
    | cons b L ih => cases h : disjointB a b <;> simp [h] <;> omega
  rw [hi,hd,complement,List.length_erase_of_mem ha]

theorem pair_partition_nat {F : List Mask} (hN : F.Nodup) (htr : ∀ e ∈ F, triple e) :
    2*(intersectionPairs F).length + 2*(disjointPairs F).length =
      (F.length - 1)*F.length := by
  have hh : F.map (fun a => intersectionDegree F a + F.countP (disjointB a)) =
      F.map (fun _ => F.length - 1) :=
    List.map_congr_left (fun a ha => pair_neighbor_partition hN ha (htr a ha))
  have h := congrArg List.sum hh
  rw [sum_map_add_nat_moment,intersectionDegree_sum_eq_twice_pairs,
    sum_ordered_disjoint_eq_double F htr] at h
  exact h.trans (sum_map_constant_nat (fun _ _ => rfl))

theorem intersectionPairs_twice_int {F : List Mask} (hN : F.Nodup)
    (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hm : 1 ≤ F.length) :
    2 * ((intersectionPairs F).length : Int) = (degreeSquareSum F : Int) - 3 * (F.length : Int) := by
  have h1 := congrArg (fun n : Nat => (n : Int)) (pair_partition_nat hN htr)
  simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub hm,Int.sub_mul] at h1
  have h2 := congrArg (fun n : Nat => (n : Int)) (actual_disjoint_pairs_moment htr hl hN)
  simp only [Int.natCast_add,Int.natCast_mul,Int.mul_add] at h2
  omega

theorem intersectionEdgeIncidences_twice_int {F : List Mask}
    (hN : F.Nodup) (htr : ∀ e ∈ F, triple e) (hl : Linear F) (hm : 2 ≤ F.length) :
    2 * (intersectionTripleEdgeIncidences F : Int) =
      ((F.length : Int) - 2) * ((degreeSquareSum F : Int) - 3 * (F.length : Int)) := by
  rw [intersectionTripleEdgeIncidences_eq_pairs F hN,Int.natCast_mul,Int.ofNat_sub hm]
  have hh := intersectionPairs_twice_int hN htr hl (by omega : 1 ≤ F.length)
  rw [← hh]
  change 2 * (((F.length : Int) - 2) * ((intersectionPairs F).length : Int)) =
      ((F.length : Int) - 2) * (2 * ((intersectionPairs F).length : Int))
  ac_rfl

private theorem star_factor_cast {F : List Mask} (hmin : MinDegree F) (p : Label) :
    ((labelDegree F p * (labelDegree F p - 1) * (labelDegree F p - 2) : Nat) : Int) =
      (labelDegree F p : Int)^3 - 3*(labelDegree F p : Int)^2 + 2*(labelDegree F p : Int) := by
  have h1 : 1 ≤ labelDegree F p := Nat.le_trans (by decide : 1 ≤ 4) (hmin p)
  have h2 : 2 ≤ labelDegree F p := Nat.le_trans (by decide : 2 ≤ 4) (hmin p)
  simp only [Int.natCast_mul,Int.ofNat_sub h1,Int.ofNat_sub h2]
  change (labelDegree F p : Int) * ((labelDegree F p : Int)-1) * ((labelDegree F p : Int)-2) = _
  grind

private theorem sum_poly_int {α : Type} (L : List α) (f : α → Int) :
    (L.map (fun a => f a^3 - 3*f a^2 + 2*f a)).sum =
      (L.map (fun a => f a^3)).sum - 3*(L.map (fun a => f a^2)).sum + 2*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
    omega

theorem star_factor_sum {F : List Mask} (htr : ∀ e ∈ F, triple e) (hmin : MinDegree F) :
    (((List.finRange 14).map (fun p => labelDegree F p *
        (labelDegree F p-1)*(labelDegree F p-2))).sum : Int) =
      degreeCubeSumInt F - 3*(degreeSquareSum F : Int) + 6*(F.length : Int) := by
  rw [nat_sum_cast]
  have hm :
      (List.finRange 14).map (fun p => ((labelDegree F p*(labelDegree F p-1)*
          (labelDegree F p-2) : Nat) : Int)) =
      (List.finRange 14).map (fun p => (labelDegree F p : Int)^3 -
          3*(labelDegree F p : Int)^2 + 2*(labelDegree F p : Int)) :=
    List.map_congr_left (fun p _ => star_factor_cast hmin p)
  rw [hm,sum_poly_int]
  have hs2 : ((List.finRange 14).map (fun p => (labelDegree F p : Int)^2)).sum =
      (degreeSquareSum F : Int) := by
    unfold degreeSquareSum
    rw [nat_sum_cast]
    simp only [Int.natCast_pow]
  have hs1 : ((List.finRange 14).map (fun p => (labelDegree F p : Int))).sum =
      3*(F.length : Int) := by
    rw [← nat_sum_cast]
    change ((labels.map (labelDegree F)).sum : Int) = _
    rw [actual_label_degree_sum F htr,Int.natCast_mul]
    rfl
  rw [hs2,hs1]
  unfold degreeCubeSumInt
  omega

theorem intersection_triangle_int {F : List Mask} (htr : ∀ e ∈ F, triple e)
    (hl : Linear F) (hN : F.Nodup) (hmin : MinDegree F) :
    6*((intersectionTriangles F).length : Int) =
      degreeCubeSumInt F - 3*(degreeSquareSum F : Int) +
        ((orderedUsedTriangles F).length : Int) := by
  have h := congrArg (fun n : Nat => (n : Int))
      (actual_intersection_triangles_star_used_decomposition hN htr hl)
  simp only [Int.natCast_add,Int.natCast_mul] at h
  rw [star_factor_sum htr hmin] at h
  omega

#print axioms all_triples_int
#print axioms intersectionEdgeIncidences_twice_int
#print axioms intersection_triangle_int
end ShanDenseSemantics.ExactMoment.ActualAssembly

