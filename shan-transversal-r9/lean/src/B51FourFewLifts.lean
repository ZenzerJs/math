import B51FourSixProfile
set_option autoImplicit false
macro "b51FewLiftsPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_sum_map_const" => b51FewLiftsPriv% ShanRankNineArithmetic.sum_map_const
local notation "RT_sum_map_le" => b51FewLiftsPriv% ShanRankNineArithmetic.sum_map_le
local notation "RT_perm_nat_sum" => b51FewLiftsPriv% ShanRankNineArithmetic.perm_nat_sum
local notation "RT_quad_packing_stars_perm_outside" => b51FewLiftsPriv% ShanRankNineArithmetic.B50Common.quad_packing_stars_perm_outside
local notation "RT_sum_flatmap_nat" => b51FewLiftsPriv% ShanRankNineArithmetic.B51Geometry.sum_flatmap_nat
local notation "RT_commonPoint" => b51FewLiftsPriv% ShanRankNineArithmetic.commonPoint
local notation "RT_at_most_one_common" => b51FewLiftsPriv% ShanRankNineArithmetic.at_most_one_common
local notation "RT_transpose" => b51FewLiftsPriv% ShanRankNineArithmetic.transpose
local notation "RT_sum_map_add" => b51FewLiftsPriv% ShanRankNineArithmetic.sum_map_add
local notation "RT_sum_map_mul_left" => b51FewLiftsPriv% ShanRankNineArithmetic.sum_map_mul_left
local notation "RT_star_iff" => b51FewLiftsPriv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => b51FewLiftsPriv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_line_info" => b51FewLiftsPriv% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "RT_outer_point_info" => b51FewLiftsPriv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "RT_outerMatching" => b51FewLiftsPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_star_anchor_outer" => b51FewLiftsPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49
theorem anchor_with_at_most_one_lift {H : Hypergraph} (hH : H.Valid)
    (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (hSmall : degreeCountOn (clear H Q) (clear H Q).vertices 3<8) :
    ∃ a∈Q, ((H.star a).map (threeHits (clear H Q))).sum≤1 := by
  classical
  let K := clear H Q
  let F := fun a => ((H.star a).map (threeHits K)).sum
  have hK := clear_valid hH Q
  have hSub := (clear_edges_sublist H Q).subset
  have ht3 : (pointsAtDegree K 3).length<8 := by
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
  have hs : ∀ a∈Q, 2≤F a := by
    intro a ha
    by_cases hh : 2≤F a
    · exact hh
    · exact False.elim (hn ⟨a,ha,show F a≤1 by omega⟩)
  have hb := RT_sum_map_le Q (fun _=>2) F hs
  rw [RT_sum_map_const,hQ4] at hb
  omega
#print axioms anchor_with_at_most_one_lift

def singletonContact (K : Hypergraph) (e w : List Nat) : Bool :=
  w.any (fun x=>decide (x∈e ∧ K.degree x=1))
def singletonLines (H K : Hypergraph) (a : Nat) (w : List Nat) : List (List Nat) :=
  (H.star a).filter (fun e=>singletonContact K e w)
theorem singleton_contacts_capped {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q)
    {w : List Nat} (hw : w∈(clear H Q).edges) :
    (singletonLines H (clear H Q) a w).length ≤ degreeCountOn (clear H Q) w 3 := by
  classical
  let K := clear H Q
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let L := singletonLines H K a w
  have hnotA : a∉w := ((mem_clear_edges H Q w).mp hw).2 a ha
  have hw1 (e : List Nat) (he : e∈L) : ∃ x∈w,x∈e ∧ K.degree x=1 := by
    obtain ⟨x,hx,hB⟩ := List.any_eq_true.mp (List.mem_filter.mp he).2
    exact ⟨x,hx,decide_eq_true_eq.mp hB⟩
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

#print axioms singleton_contacts_capped
end ShanRankNineArithmetic.B51Geometry.FourSix
