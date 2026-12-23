import B51Four5444PinIntegrated
set_option autoImplicit false
macro "b51Priv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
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
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem lift_free_anchor_of_fewer_than_four_triples {H : Hypergraph} (hH : H.Valid)
    (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (hSmall : degreeCountOn (clear H Q) (clear H Q).vertices 3<4) :
    ∃ a∈Q, ∀ e∈H.star a, threeHits (clear H Q) e=0 := by
  classical
  let K := clear H Q
  let F := fun a => ((H.star a).map (threeHits K)).sum
  have hK := clear_valid hH Q
  have hSub := (clear_edges_sublist H Q).subset
  have ht3 : (pointsAtDegree K 3).length<4 := by
    simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using hSmall
  have hThree : ((outsideLines H K).map (threeHits K)).sum≤(pointsAtDegree K 3).length := by
    have hb := exterior_degree_count_bound hH hK hSub hMax 3 (by decide)
    change ((outsideLines H K).map (threeHits K)).sum≤(pointsAtDegree K 3).length*1 at hb
    simpa only [Nat.mul_one] using hb
  have heq := RT_perm_nat_sum ((RT_quad_packing_stars_perm_outside hH hQ).map (threeHits K))
  rw [List.map_flatMap,RT_sum_flatmap_nat] at heq
  change (Q.map F).sum=((outsideLines H K).map (threeHits K)).sum at heq
  apply Classical.byContradiction
  intro hn
  have hs : ∀ a∈Q,1≤F a := by
    intro a ha
    by_cases hh : 1≤F a
    · exact hh
    have hF : F a=0 := by omega
    apply False.elim
    apply hn
    refine ⟨a,ha,?_⟩
    intro e he
    have hp := RT_perm_nat_sum ((List.perm_cons_erase he).map (threeHits K))
    rw [List.map_cons,List.sum_cons] at hp
    change F a=threeHits K e+(((H.star a).erase e).map (threeHits K)).sum at hp
    change threeHits K e=0
    omega
  have hb := RT_sum_map_le Q (fun _=>1) F hs
  rw [RT_sum_map_const,hQ4] at hb
  omega
#print axioms lift_free_anchor_of_fewer_than_four_triples

def anchorHoleLines (H K : Hypergraph) (a : Nat) (w : List Nat) : List (List Nat) :=
  (H.star a).filter (fun e => physicalHole K e w)

theorem outer_support_iff_not_physical_hole {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid)
    (hSub : K.edges⊆H.edges) {e w : List Nat} (he : e∈outsideLines H K) (hw : w∈K.edges) :
    w∈(RT_outerMatching hH hK hSub e he).support ↔ w∉physicalHoleList K e := by
  constructor
  · intro hs hh
    exact (hole_not_in_outer_support hH hK hSub he hh) hs
  · intro hn
    classical
    have hW : ∃ x∈e,K.degree x=2 ∧ w∈K.star x := by
      apply Classical.byContradiction
      intro h
      exact hn (physicalHole_spec.mpr ⟨hw,h⟩)
    obtain ⟨x,hxe,hx2,hxw⟩ := hW
    apply List.mem_flatMap.mpr
    refine ⟨K.star x,?_ ,hxw⟩
    apply List.mem_map.mpr
    exact ⟨x,(RT_outer_point_info).mpr ⟨hxe,hx2⟩,rfl⟩

theorem lift_free_anchor_holes_pointwise_cap {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) (hFree : ∀ e∈H.star a, threeHits (clear H Q) e=0)
    {w : List Nat} (hw : w∈(clear H Q).edges) :
    (anchorHoleLines H (clear H Q) a w).length ≤ degreeCountOn (clear H Q) w 3 := by
  classical
  let K := clear H Q
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let L := anchorHoleLines H K a w
  have hnotA : a∉w := ((mem_clear_edges H Q w).mp hw).2 a ha
  have hw1 (e : List Nat) (he : e∈L) : ∃ x∈w,x∈e ∧ K.degree x=1 := by
    obtain ⟨heA,hBool⟩ := List.mem_filter.mp he
    have heO := RT_star_anchor_outer ha heA
    have hHole : w∈physicalHoleList K e := List.mem_filter.mpr ⟨hw,hBool⟩
    obtain ⟨x,hxe,hxw⟩ := RT_commonPoint hH ((RT_outside_line_info).mp heO).1 (hSub hw)
    have hxpos : 0<K.degree x := List.countP_pos_iff.mpr ⟨w,hw,decide_eq_true hxw⟩
    have hx3 : K.degree x≠3 := fun h=>List.countP_eq_zero.mp (hFree e heA) x hxe (decide_eq_true h)
    have hx2 : K.degree x≠2 := fun h=>(physicalHole_spec.mp hHole).2 ⟨x,hxe,h,(RT_star_iff).mpr ⟨hw,hxw⟩⟩
    have hx1 : K.degree x=1 := by have hb : K.degree x≤3 := hD x; omega
    exact ⟨x,hxw,hxe,hx1⟩
  let pick : (e : List Nat) → e∈L → Nat := fun e he => Classical.choose (hw1 e he)
  have hpick (e : List Nat) (he : e∈L) : pick e he ∈ w ∧ pick e he ∈ e ∧ K.degree (pick e he)=1 :=
    Classical.choose_spec (hw1 e he)
  have hL : L.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hH.2.1)
  let P := L.pmap pick (fun _ h=>h)
  have hP : P.Nodup := by
    change (L.pmap pick (fun _ h=>h)).Pairwise (· ≠ ·)
    exact hL.pmap (fun _ h=>h) (by
      intro e he g hg heg heq
      have heA := (RT_star_iff).mp (List.mem_filter.mp he).1
      have hgA := (RT_star_iff).mp (List.mem_filter.mp hg).1
      have hx := hpick e he
      have hy := hpick g hg
      have hax : a=pick e he := RT_at_most_one_common hH heA.1 hgA.1 heg heA.2 hx.2.1 hgA.2 (heq.symm ▸ hy.2.1)
      exact hnotA (hax.symm ▸ hx.1))
  have hIncl : P⊆w.filter (fun x=>decide (K.degree x=1)) := by
    intro x hx
    obtain ⟨e,he,heq⟩ := List.mem_pmap.mp hx
    have hh := hpick e he
    exact List.mem_filter.mpr ⟨heq ▸ hh.1,decide_eq_true (heq ▸ hh.2.2)⟩
  have hh := hP.length_le_of_subset hIncl
  change (L.pmap pick (fun _ h=>h)).length ≤ _ at hh
  rw [List.length_pmap, ←List.countP_eq_length_filter] at hh
  exact Nat.le_trans hh (Nat.le_of_eq (residual_10_degree_balance hK hmK hD hw).symm)

theorem anchor_hole_count_transpose (H K : Hypergraph) (a : Nat) :
    ((H.star a).map (fun e=>(physicalHoleList K e).length)).sum =
      (K.edges.map (fun w=>(anchorHoleLines H K a w).length)).sum := by
  simpa only [physicalHoleList,anchorHoleLines,←List.countP_eq_length_filter] using
    RT_transpose (H.star a) K.edges (physicalHole K)

theorem lift_free_anchor_three_profile_bounds {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) (hMax : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ (a : Nat) (ha : a∈Q), (∀ e∈H.star a,threeHits K e=0) ∧
      (∀ w∈K.edges,(anchorHoleLines H K a w).length≤degreeCountOn K w 3) ∧
      (∀ w∈K.edges,degreeCountOn K w 3=0 → ∀ e (he : e∈H.star a),
        w∈(RT_outerMatching hH (clear_valid hH Q) (clear_edges_sublist H Q).subset e
          (RT_star_anchor_outer ha he)).support) ∧
      ((H.star a).map (fun e=>(physicalHoleList K e).length)).sum≤9 ∧
      16≤((H.star a).map (twoHits K)).sum ∧
      ((H.star a).map (fun e=>5-twoHits K e)).sum≤4 := by
  let K := clear H Q
  have h3' : degreeCountOn K K.vertices 3=3 := h3
  have hsmall : degreeCountOn K K.vertices 3<4 := by omega
  obtain ⟨a,ha,hFree⟩ := lift_free_anchor_of_fewer_than_four_triples hH hMax hQ hQ4 hsmall
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let Z := H.star a
  have hZ : Z.length=4 := (RT_star_len H a).trans (hQ.1 a ha).2
  have hCap (w : List Nat) (hw : w∈K.edges) :
      (anchorHoleLines H K a w).length≤degreeCountOn K w 3 :=
    lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hw
  have hAgg : (Z.map (fun e=>(physicalHoleList K e).length)).sum≤9 := by
    rw [anchor_hole_count_transpose]
    have hh := RT_sum_map_le K.edges (fun w=>(anchorHoleLines H K a w).length) (fun w=>degreeCountOn K w 3) hCap
    have ht3 : (pointsAtDegree K 3).length=3 := by
      simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using h3
    rw [degree_count_sum_total hK 3 (by decide), ht3] at hh
    exact hh
  have hPoint (e : List Nat) (he : e∈Z) : (physicalHoleList K e).length+2*twoHits K e=10 :=
    (physicalHole_label_count hH hK (clear_edges_sublist H Q).subset (RT_star_anchor_outer ha he)).trans hmK
  have hPair : 16≤(Z.map (twoHits K)).sum := by
    have hh : (Z.map (fun e=>(physicalHoleList K e).length+2*twoHits K e)).sum=40 := by
      rw [List.map_congr_left hPoint,RT_sum_map_const,hZ]
    rw [RT_sum_map_add,RT_sum_map_mul_left] at hh
    omega
  have hDef : (Z.map (fun e=>5-twoHits K e)).sum≤4 := by
    have hp (e : List Nat) (he : e∈Z) : (5-twoHits K e)+twoHits K e=5 := by
      have hh := hPoint e he
      omega
    have hh : (Z.map (fun e=>(5-twoHits K e)+twoHits K e)).sum=20 := by
      rw [List.map_congr_left hp,RT_sum_map_const,hZ]
    rw [RT_sum_map_add] at hh
    omega
  refine ⟨a,ha,hFree,hCap,?_,hAgg,hPair,hDef⟩
  intro w hw hout e he
  apply (outer_support_iff_not_physical_hole hH hK (clear_edges_sublist H Q).subset
    (RT_star_anchor_outer ha he) hw).mpr
  intro hHole
  have hmem : e∈anchorHoleLines H K a w := List.mem_filter.mpr ⟨he,(List.mem_filter.mp hHole).2⟩
  have hpos := List.length_pos_of_mem hmem
  have hh := hCap w hw
  change degreeCountOn K w 3=0 at hout
  omega

#print axioms outer_support_iff_not_physical_hole
#print axioms lift_free_anchor_holes_pointwise_cap
#print axioms anchor_hole_count_transpose
#print axioms lift_free_anchor_three_profile_bounds
end ShanRankNineArithmetic.B51Geometry
