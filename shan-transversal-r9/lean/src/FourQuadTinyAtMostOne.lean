import FourTriplePreviousOnly
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.Four4444
open LoFaroGeometry B50Common RainbowB49 B51Zero
local notation "RT_sum_map_const" => b51Priv% ShanRankNineArithmetic.sum_map_const
local notation "RT_sum_map_le" => b51Priv% ShanRankNineArithmetic.sum_map_le
local notation "RT_perm_nat_sum" => b51Priv% ShanRankNineArithmetic.perm_nat_sum
local notation "RT_quad_packing_stars_perm_outside" => b51Priv% ShanRankNineArithmetic.B50Common.quad_packing_stars_perm_outside
local notation "RT_sum_flatmap_nat" => b51Priv% ShanRankNineArithmetic.B51Geometry.sum_flatmap_nat
local notation "RT_commonPoint" => b51Priv% ShanRankNineArithmetic.commonPoint
local notation "RT_at_most_one_common" => b51Priv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_transpose" => b51Priv% ShanRankNineArithmetic.transpose
local notation "RT_sum_map_add" => b51Priv% ShanRankNineArithmetic.sum_map_add
local notation "RT_sum_map_mul_left" => b51Priv% ShanRankNineArithmetic.sum_map_mul_left
local notation "RT_star_iff" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_line_info" => b51Priv% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "RT_outer_point_info" => b51Priv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => b51Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_star_anchor_outer" => b51Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer

/-- Conceptual replacement for the two historic separate <=1 numeric replays.
 At most three misses in total force at least 18 two-contact pairs at
 one lift-free star, already impossible by the shared high-degree check. -/
theorem low_at_most_one_excluded {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
   (hm : H.m=26) (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q)
   (hQ4 : Q.length=4) (hlow : degreeCountOn (clear H Q) (clear H Q).vertices 3≤1) : False := by
  let K := clear H Q
  have h1' : degreeCountOn K K.vertices 3≤1 := hlow
  have hsmall : degreeCountOn K K.vertices 3<4 := by omega
  obtain ⟨a,ha,hFree⟩ := lift_free_anchor_of_fewer_than_four_triples hH hMax hQ hQ4 hsmall
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let Z := H.star a
  have hZ : Z.length=4 := (RT_star_len H a).trans (hQ.1 a ha).2
  have hCap (w : List Nat) (hw : w∈K.edges) :
      (anchorHoleLines H K a w).length≤degreeCountOn K w 3 :=
    lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hw
  have hAgg : (Z.map (fun e=>(physicalHoleList K e).length)).sum≤3 := by
    rw [anchor_hole_count_transpose]
    have hh := RT_sum_map_le K.edges (fun w=>(anchorHoleLines H K a w).length) (fun w=>degreeCountOn K w 3) hCap
    have ht3 : (pointsAtDegree K 3).length≤1 := by
      simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using hlow
    rw [degree_count_sum_total hK 3 (by decide)] at hh
    change (K.edges.map (fun w=>(anchorHoleLines H K a w).length)).sum≤(pointsAtDegree K 3).length*3 at hh
    omega
  have hPoint (e : List Nat) (he : e∈Z) : (physicalHoleList K e).length+2*twoHits K e=10 :=
    (physicalHole_label_count hH hK (clear_edges_sublist H Q).subset (RT_star_anchor_outer ha he)).trans hmK
  have hPair : 18≤(Z.map (twoHits K)).sum := by
    have hh : (Z.map (fun e=>(physicalHoleList K e).length+2*twoHits K e)).sum=40 := by
      rw [List.map_congr_left hPoint,RT_sum_map_const,hZ]
    rw [RT_sum_map_add,RT_sum_map_mul_left] at hh
    omega
  exact fourTriple_no_sum18 certified_deficit_two_rows hH ht hm hQ hQ4 ha hPair
#print axioms low_at_most_one_excluded
end ShanRankNineArithmetic.B51Geometry.Four4444
