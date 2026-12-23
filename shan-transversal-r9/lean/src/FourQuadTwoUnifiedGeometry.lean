import B51TwoFinalHoleTransport
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
macro "b51OldTwoTag% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_sum_map_add" => b51OldTwoTag% ShanRankNineArithmetic.sum_map_add
local notation "RT_sum_map_const" => b51OldTwoTag% ShanRankNineArithmetic.sum_map_const
local notation "RT_sum_map_le" => b51OldTwoTag% ShanRankNineArithmetic.sum_map_le
local notation "RT_sum_map_mul_left" => b51OldTwoTag% ShanRankNineArithmetic.sum_map_mul_left
local notation "RT_perm_nat_sum" => b51OldTwoTag% ShanRankNineArithmetic.perm_nat_sum
local notation "RT_support_mem" => b51OldTwoTag% ShanRankNineArithmetic.RainbowB49.support_mem
local notation "RT_quadruple_of_length_four" => b51OldTwoTag% ShanLoFaroSevenChecker.quadruple_of_length_four
local notation "RT_star_iff" => b51OldTwoTag% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "RT_star_len" => b51OldTwoTag% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outside_lines_length" => b51OldTwoTag% ShanRankNineArithmetic.B50Common.outside_lines_length
local notation "RT_quad_packing_stars_perm_outside" => b51OldTwoTag% ShanRankNineArithmetic.B50Common.quad_packing_stars_perm_outside
local notation "RT_outerMatching" => b51OldTwoTag% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51OldTwoTag% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51OldTwoTag% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51OldTwoTag% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_original_26_rainbow_four_forbidden" => b51OldTwoTag% ShanRankNineArithmetic.B51Geometry.original_26_rainbow_four_forbidden
local notation "RT_sum_flatmap_nat" => b51OldTwoTag% ShanRankNineArithmetic.B51Geometry.sum_flatmap_nat
local notation "RT_outer_support_subset" => b51OldTwoTag% ShanRankNineArithmetic.B51Geometry.outer_support_subset
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem two_triples_deficit_dichotomy {H : Hypergraph}
    (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26) (hd : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2) :
    let K := clear H Q
    (∃ a∈Q,18≤((H.star a).map (twoHits K)).sum) ∨
    ((∀ a∈Q,((H.star a).map (twoHits K)).sum=17) ∧
      ((outsideLines H K).map (oneHits K)).sum=18 ∧
      ((outsideLines H K).map (threeHits K)).sum=2) := by
  classical
  let K := clear H Q
  let O := outsideLines H K
  let F := fun a => ((H.star a).map (twoHits K)).sum
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  change K.m=10 at hmK
  have hSub := (clear_edges_sublist H Q).subset
  have ht3 : (pointsAtDegree K 3).length=2 := by
    simpa only [pointsAtDegree,degreeCountOn,List.countP_eq_length_filter] using h2
  have ht1 : (pointsAtDegree K 1).length=6 := by
    have ha := degree_count_sum_total hK 3 (by decide)
    have hb := degree_count_sum_total hK 1 (by decide)
    calc
      (pointsAtDegree K 1).length = (K.edges.map (fun e=>degreeCountOn K e 1)).sum := by
        simpa only [Nat.mul_one] using hb.symm
      _ = (K.edges.map (fun e=>degreeCountOn K e 3)).sum :=
        congrArg List.sum (List.map_congr_left (fun e he=>(residual_10_degree_balance hK hmK hD he).symm))
      _ = 6 := by rw [ha,ht3]
  have hOne := exterior_degree_count_bound hH hK hSub hd 1 (by decide)
  have hThree := exterior_degree_count_bound hH hK hSub hd 3 (by decide)
  rw [ht1] at hOne
  rw [ht3] at hThree
  change (O.map (oneHits K)).sum≤18 at hOne
  change (O.map (threeHits K)).sum≤2 at hThree
  have hO := RT_outside_lines_length hH hK hSub
  change K.m+O.length=H.m at hO
  have hO₁ : O.length=16 := by omega
  have hTot : (O.map (fun e=>oneHits K e+2*twoHits K e+3*threeHits K e)).sum=160 := by
    rw [List.map_congr_left (fun e he=>(exterior_incidence_with_triples hH hSub hD he).trans hmK),
      RT_sum_map_const,hO₁]
  rw [RT_sum_map_add,RT_sum_map_add,RT_sum_map_mul_left,RT_sum_map_mul_left] at hTot
  have hP := (RT_quad_packing_stars_perm_outside hH hQ).map (twoHits K)
  have hEq := RT_perm_nat_sum hP
  rw [List.map_flatMap,RT_sum_flatmap_nat] at hEq
  change (Q.map F).sum=(O.map (twoHits K)).sum at hEq
  by_cases hBig : ∃ a∈Q,18≤F a
  · exact Or.inl hBig
  right
  change (∀ a∈Q,F a=17) ∧ (O.map (oneHits K)).sum=18 ∧ (O.map (threeHits K)).sum=2
  have hc (a : Nat) (ha : a∈Q) : F a≤17 := by
    by_cases h : 18≤F a
    · exact False.elim (hBig ⟨a,ha,h⟩)
    · omega
  have hs := RT_sum_map_le Q F (fun _=>17) hc
  rw [RT_sum_map_const,hQ4] at hs
  refine ⟨?_,by omega,by omega⟩
  intro a ha
  have hh := RT_sum_map_le (Q.erase a) F (fun _=>17) (fun b hb=>hc b (List.mem_of_mem_erase hb))
  rw [RT_sum_map_const,List.length_erase_of_mem ha,hQ4] at hh
  have hE := RT_perm_nat_sum ((List.perm_cons_erase ha).map F)
  rw [List.map_cons,List.sum_cons] at hE
  change (Q.map F).sum=F a+((Q.erase a).map F).sum at hE
  exact Nat.le_antisymm (hc a ha) (by omega)
#print axioms two_triples_deficit_dichotomy
end ShanRankNineArithmetic.B51Geometry

namespace B51TwoDeficitGeometry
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
end B51TwoDeficitGeometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem paired_group_from_eighteen {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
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
  obtain ⟨i,j,k,l,hperm,hi,hj,hprof⟩ := B51TwoDeficitGeometry.highProfile a₀ a₁ a₂ a₃ hs
  let W : Fin 4 → List Nat := fun i=> [e,f,g,d][i.val]'(by simp)
  have hMap (n : Fin 4) : B51TwoDeficitGeometry.coord a₀ a₁ a₂ a₃ n=twoHits K (W n) := by
    have h : n=0∨n=1∨n=2∨n=3 := (by decide +kernel : ∀ n : Fin 4,n=0∨n=1∨n=2∨n=3) n
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  simp only [hMap] at hi hj hprof
  exact ⟨W i,W j,W k,W l,(List.Perm.of_eq hL).trans (hperm.map W),hi,hj,hprof⟩
#print axioms paired_group_from_eighteen
end ShanRankNineArithmetic.B51Geometry

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem no_four_quad_group_at_least_eighteen (hFinite : B51Zero.DeficitTwoRows)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) (hBig : 18≤((H.star a).map (twoHits (clear H Q))).sum) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  obtain ⟨e,f,g,d,hP,h5e,h5f,hShape⟩ := paired_group_from_eighteen hH ht hm hQ hQ4 ha hBig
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
#print axioms no_four_quad_group_at_least_eighteen
end ShanRankNineArithmetic.B51Geometry

namespace B51TwoDeficitGeometry
theorem exactProfile : ∀ a b c d : Fin 6, a.val+b.val+c.val+d.val=17 →
    ∃ i j k l : Fin 4, ([0,1,2,3] : List (Fin 4)).Perm [i,j,k,l] ∧
      coord a b c d i=5 ∧
      ((coord a b c d j=5 ∧ coord a b c d k=5 ∧ coord a b c d l=2) ∨
       (coord a b c d j=5 ∧ coord a b c d k=4 ∧ coord a b c d l=3) ∨
       (coord a b c d j=4 ∧ coord a b c d k=4 ∧ coord a b c d l=4)) := by decide +kernel
#print axioms exactProfile
end B51TwoDeficitGeometry
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49
theorem paired_group_from_seventeen {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) (hExact : ((H.star a).map (twoHits (clear H Q))).sum=17) :
    let K := clear H Q
    ∃ e f g d, (H.star a).Perm [e,f,g,d] ∧ twoHits K e=5 ∧
      ((twoHits K f=5 ∧ twoHits K g=5 ∧ twoHits K d=2) ∨
       (twoHits K f=5 ∧ twoHits K g=4 ∧ twoHits K d=3) ∨
       (twoHits K f=4 ∧ twoHits K g=4 ∧ twoHits K d=4)) := by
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
  have hs : a₀.val+a₁.val+a₂.val+a₃.val=17 := by
    simp [hL] at hExact
    change twoHits K e+twoHits K f+twoHits K g+twoHits K d=17
    change twoHits K e+(twoHits K f+(twoHits K g+twoHits K d))=17 at hExact
    omega
  obtain ⟨i,j,k,l,hperm,hi,hprof⟩ := B51TwoDeficitGeometry.exactProfile a₀ a₁ a₂ a₃ hs
  let W : Fin 4 → List Nat := fun i=> [e,f,g,d][i.val]'(by simp)
  have hMap (n : Fin 4) : B51TwoDeficitGeometry.coord a₀ a₁ a₂ a₃ n=twoHits K (W n) := by
    have h : n=0∨n=1∨n=2∨n=3 := (by decide +kernel : ∀ n : Fin 4,n=0∨n=1∨n=2∨n=3) n
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  simp only [hMap] at hi hprof
  exact ⟨W i,W j,W k,W l,(List.Perm.of_eq hL).trans (hperm.map W),hi,hprof⟩
#print axioms paired_group_from_seventeen
theorem lift_free_5543_checked_from_rows (hRows : B51Zero.Hole5543Rows)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {e f g d : List Nat}
    (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h3d : twoHits (clear H Q) d=3)
    {w : List Nat} (hwg : w∈physicalHoleList (clear H Q) g)
    (hwd : w∈physicalHoleList (clear H Q) d) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  let A := RT_outerMatching hH hK hSub e (RT_star_anchor_outer ha he)
  let B := RT_outerMatching hH hK hSub f (RT_star_anchor_outer ha hf)
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub d (RT_star_anchor_outer ha hd)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  have hHole : ∃ w∈K.edges,w∉C.support ∧ w∉D.support := ⟨w,(physicalHole_spec.mp hwg).1,
    hole_not_in_outer_support hH hK hSub (RT_star_anchor_outer ha hg) hwg,
    hole_not_in_outer_support hH hK hSub (RT_star_anchor_outer ha hd) hwd⟩
  have hr : FourPhysicalRainbow A B C D := B51Zero.physical_5543_with_common_hole hRows hK.2.1 hmK A B C D
    (RT_outer_support_subset hH hK hSub _) (RT_outer_support_subset hH hK hSub _)
    (RT_outer_support_subset hH hK hSub _) (RT_outer_support_subset hH hK hSub _)
    ((RT_outer_matching_length hH hK hSub _).trans h5e) ((RT_outer_matching_length hH hK hSub _).trans h5f)
    ((RT_outer_matching_length hH hK hSub _).trans h4g) (Nat.le_of_eq ((RT_outer_matching_length hH hK hSub _).trans h3d).symm)
    hHole (RT_outer_matching_separated hH ha he hf hef) (RT_outer_matching_separated hH ha he hg heg)
    (RT_outer_matching_separated hH ha he hd hed) (RT_outer_matching_separated hH ha hf hg hfg)
    (RT_outer_matching_separated hH ha hf hd hfd) (RT_outer_matching_separated hH ha hg hd hgd)
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN hr
#print axioms lift_free_5543_checked_from_rows
theorem exclude_four_quad_two_from_rows (hHigh : B51Zero.DeficitTwoRows) (hHole : B51Zero.Hole5543Rows)
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    (hMax : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h2 : degreeCountOn (clear H Q) (clear H Q).vertices 3=2) : False := by
  let K := clear H Q
  rcases two_triples_deficit_dichotomy hH ht hm hMax hQ hQ4 h2 with ⟨a,ha,hBig⟩|⟨hGroup,_,_⟩
  · exact no_four_quad_group_at_least_eighteen hHigh hH ht hm hQ hQ4 ha hBig
  obtain ⟨a,ha,hF,u,hu,v,hv,huv,w,huw,hvw⟩ :=
    lift_free_group_has_shared_hole hH ht hm hMax hQ hQ4 h2 hGroup
  obtain ⟨e,f,g,d,hP,h5e,hCase⟩ := paired_group_from_seventeen hH ht hm hQ hQ4 ha (hGroup a ha)
  have eA : e∈H.star a := hP.symm.subset (by simp)
  have fA : f∈H.star a := hP.symm.subset (by simp)
  have gA : g∈H.star a := hP.symm.subset (by simp)
  have dA : d∈H.star a := hP.symm.subset (by simp)
  have hN : ([e,f,g,d] : List (List Nat)).Nodup := hP.nodup_iff.mp (List.filter_sublist.nodup hH.2.1)
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hu4 := hole_edge_is_not_full hH hK hSub hmK (RT_star_anchor_outer ha hu) huw
  have hv4 := hole_edge_is_not_full hH hK hSub hmK (RT_star_anchor_outer ha hv) hvw
  have membership (l : List Nat) (hl : l∈H.star a) : l=e∨l=f∨l=g∨l=d := by simpa using hP.subset hl
  change twoHits K e=5 at h5e
  change twoHits K u≤4 at hu4
  change twoHits K v≤4 at hv4
  rcases hCase with ⟨h5f,h5g,_⟩ | ⟨h5f,h4g,h3d⟩ | ⟨h4f,h4g,h4d⟩
  · change twoHits K f=5 at h5f
    change twoHits K g=5 at h5g
    have only (l : List Nat) (hl : l∈H.star a) (hl4 : twoHits K l≤4) : l=d := by
      rcases membership l hl with q|q|q|q
      · rw [q] at hl4
        omega
      · rw [q] at hl4
        omega
      · rw [q] at hl4
        omega
      · exact q
    exact huv ((only u hu hu4).trans (only v hv hv4).symm)
  · change twoHits K f=5 at h5f
    have only (l : List Nat) (hl : l∈H.star a) (hl4 : twoHits K l≤4) : l=g∨l=d := by
      rcases membership l hl with q|q|q|q
      · rw [q] at hl4
        omega
      · rw [q] at hl4
        omega
      · exact Or.inl q
      · exact Or.inr q
    have hBoth : w∈physicalHoleList K g ∧ w∈physicalHoleList K d := by
      rcases only u hu hu4 with ug|ud <;> rcases only v hv hv4 with vg|vd
      · exact False.elim (huv (ug.trans vg.symm))
      · exact ⟨ug ▸ huw,vd ▸ hvw⟩
      · exact ⟨vg ▸ hvw,ud ▸ huw⟩
      · exact False.elim (huv (ud.trans vd.symm))
    exact lift_free_5543_checked_from_rows hHole hH ht hm hQ hQ4 ha eA fA gA dA hN h5e h5f h4g h3d hBoth.1 hBoth.2
  · exact lift_free_5444_checked hH ht hm hQ hQ4 h2 ha eA fA gA dA hN h5e h4f h4g h4d hF
#print axioms exclude_four_quad_two_from_rows
end ShanRankNineArithmetic.B51Geometry
