import FourTripleStarInput
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
local notation "RT_sum_map_add" => b51Priv% ShanRankNineArithmetic.sum_map_add
local notation "RT_sum_map_const" => b51Priv% ShanRankNineArithmetic.sum_map_const
local notation "RT_sum_map_le" => b51Priv% ShanRankNineArithmetic.sum_map_le
local notation "RT_sum_map_mul_left" => b51Priv% ShanRankNineArithmetic.sum_map_mul_left
local notation "RT_perm_nat_sum" => b51Priv% ShanRankNineArithmetic.perm_nat_sum
local notation "RT_support_mem" => b51Priv% ShanRankNineArithmetic.RainbowB49.support_mem
local notation "RT_quadruple_of_length_four" => b51Priv% ShanLoFaroSevenChecker.quadruple_of_length_four
local notation "RT_star_iff" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_lines_length" => b51Priv% ShanRankNineArithmetic.B50Common.outside_lines_length
local notation "RT_quad_packing_stars_perm_outside" => b51Priv% ShanRankNineArithmetic.B50Common.quad_packing_stars_perm_outside
local notation "RT_outerMatching" => b51Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51Priv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51Priv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_original_26_rainbow_four_forbidden" => b51Priv% ShanRankNineArithmetic.B51Geometry.original_26_rainbow_four_forbidden
local notation "RT_sum_flatmap_nat" => b51Priv% ShanRankNineArithmetic.B51Geometry.sum_flatmap_nat
local notation "RT_outer_support_subset" => b51Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
namespace FourTripleHighProfile
def coord (a b c d : Fin 6) : Fin 4 → Nat
  | 0 => a.val
  | 1 => b.val
  | 2 => c.val
  | 3 => d.val
theorem highProfile : ∀ a b c d : Fin 6, 18≤a.val+b.val+c.val+d.val →
    ∃ i j k l : Fin 4, ([0,1,2,3] : List (Fin 4)).Perm [i,j,k,l] ∧
      coord a b c d i=5 ∧ coord a b c d j=5 ∧
      ((coord a b c d k=5 ∧ 3≤coord a b c d l) ∨
       (coord a b c d k=4 ∧ 4≤coord a b c d l)) := by decide +kernel
#print axioms highProfile
end FourTripleHighProfile

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem fourTriple_pair_group18 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) (hBig : 18≤((H.star a).map (twoHits (clear H Q))).sum) :
    let K := clear H Q
    ∃ e f g d, (H.star a).Perm [e,f,g,d] ∧ twoHits K e=5 ∧ twoHits K f=5 ∧
      ((twoHits K g=5 ∧ 3≤twoHits K d) ∨ (twoHits K g=4 ∧ 4≤twoHits K d)) := by
  let K := clear H Q
  obtain ⟨_,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨e,f,g,d,hL⟩ := RT_quadruple_of_length_four (H.star a)
    ((RT_star_len H a).trans (hQ.1 a ha).2)
  have hCap (l : List Nat) (hl : l∈H.star a) : twoHits K l<6 := by
    have hh := exterior_incidence_with_triples hH (clear_edges_sublist H Q).subset hD (RT_star_anchor_outer ha hl)
    change K.m=10 at hmK
    change oneHits K l + 2*twoHits K l+3*threeHits K l=K.m at hh
    omega
  let v (l : List Nat) (hl : l∈H.star a) : Fin 6 := ⟨twoHits K l,hCap l hl⟩
  let a₀ := v e (by rw [hL]; simp)
  let a₁ := v f (by rw [hL]; simp)
  let a₂ := v g (by rw [hL]; simp)
  let a₃ := v d (by rw [hL]; simp)
  have hs : 18≤a₀.val+a₁.val+a₂.val+a₃.val := by
    simp [hL] at hBig
    change 18≤twoHits K e+twoHits K f+twoHits K g+twoHits K d
    change 18≤twoHits K e+(twoHits K f+(twoHits K g+twoHits K d)) at hBig
    omega
  obtain ⟨i,j,k,l,hperm,hi,hj,hprof⟩ := FourTripleHighProfile.highProfile a₀ a₁ a₂ a₃ hs
  let W : Fin 4 → List Nat := fun i=> [e,f,g,d][i.val]'(by simp)
  have hMap (n : Fin 4) : FourTripleHighProfile.coord a₀ a₁ a₂ a₃ n=twoHits K (W n) := by
    have h : n=0∨n=1∨n=2∨n=3 := (by decide +kernel : ∀ n : Fin 4,n=0∨n=1∨n=2∨n=3) n
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  simp only [hMap] at hi hj hprof
  exact ⟨W i,W j,W k,W l,(List.Perm.of_eq hL).trans (hperm.map W),hi,hj,hprof⟩
#print axioms fourTriple_pair_group18
end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem fourTriple_no_sum18 (hFinite : B51Zero.DeficitTwoRows)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) (hBig : 18≤((H.star a).map (twoHits (clear H Q))).sum) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  obtain ⟨e,f,g,d,hP,h5e,h5f,hShape⟩ := fourTriple_pair_group18 hH ht hm hQ hQ4 ha hBig
  obtain ⟨near,hgc,hdc⟩ : ∃ near : Bool, twoHits K g=(if near then 4 else 5) ∧
      (if near then 4 else 3)≤twoHits K d := by
    rcases hShape with h|h
    · exact ⟨false,h.1,h.2⟩
    · exact ⟨true,h.1,h.2⟩
  have eA : e∈H.star a := hP.symm.subset (by simp)
  have fA : f∈H.star a := hP.symm.subset (by simp)
  have gA : g∈H.star a := hP.symm.subset (by simp)
  have dA : d∈H.star a := hP.symm.subset (by simp)
  have hN : ([e,f,g,d] : List (List Nat)).Nodup := hP.nodup_iff.mp (List.filter_sublist.nodup hH.2.1)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  let A := RT_outerMatching hH hK hSub e (RT_star_anchor_outer ha eA)
  let B := RT_outerMatching hH hK hSub f (RT_star_anchor_outer ha fA)
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha gA)
  let D := RT_outerMatching hH hK hSub d (RT_star_anchor_outer ha dA)
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hSub l hl).support⊆K.edges := RT_outer_support_subset hH hK hSub hl
  have hla : A.blocks.length=5 := (RT_outer_matching_length hH hK hSub _).trans h5e
  have hlb : B.blocks.length=5 := (RT_outer_matching_length hH hK hSub _).trans h5f
  have hlc : C.blocks.length=(if near then 4 else 5) := (RT_outer_matching_length hH hK hSub _).trans hgc
  have hld : (if near then 4 else 3)≤D.blocks.length := (RT_outer_matching_length hH hK hSub _).symm ▸ hdc
  obtain ⟨p,hp,q,hq,r,hr,s,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ := B51Zero.physical_deficit_two hFinite
    hK.2.1 hmK near A B C D (hS _) (hS _) (hS _) (hS _) hla hlb hlc hld
    (RT_outer_matching_separated hH ha eA fA hef) (RT_outer_matching_separated hH ha eA gA heg)
    (RT_outer_matching_separated hH ha eA dA hed) (RT_outer_matching_separated hH ha fA gA hfg)
    (RT_outer_matching_separated hH ha fA dA hfd) (RT_outer_matching_separated hH ha gA dA hgd)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact RT_original_26_rainbow_four_forbidden hH ht hm hQ hQ4 ha eA fA gA dA hN hx hy hz hw
    hpq hpr hps hqr hqs hrs
#print axioms fourTriple_no_sum18
end ShanRankNineArithmetic.B51Geometry

