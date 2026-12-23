import B51ThreeCommon5552Physical
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51CombinePriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_perm_nat_sum" => b51CombinePriv% ShanRankNineArithmetic.perm_nat_sum
local notation "RT_star_len" => b51CombinePriv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "RT_outerMatching" => b51CombinePriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51CombinePriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51CombinePriv% ShanRankNineArithmetic.B50Common.star_anchor_outer

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero

theorem actual_t3_three_choose_star_without_size_two {H : Hypergraph} (hH : H.Valid)
    (ht : H.Tau 9) (hm : H.m=26) (hMax : H.maxDegree=4)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h3 : degreeCountOn (clear H Q) (clear H Q).vertices 3=3) :
    let K := clear H Q
    ∃ a∈Q, (∀ e∈H.star a,threeHits K e=0) ∧
      (16≤((H.star a).map (twoHits K)).sum) ∧
      (∀ e∈H.star a,3≤twoHits K e) := by
  let K := clear H Q
  let hK := clear_valid hH Q
  let hSub := (clear_edges_sublist H Q).subset
  obtain ⟨_,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨a,ha,hFree,_,hOut,_,hPair,_⟩ := lift_free_anchor_three_profile_bounds hH ht hm hMax hQ hQ4 h3
  obtain ⟨V,x,y,z,hV,hVN,hVL,hXYZ,hModel⟩ := actual_three_residual_triple_models hH ht hm hQ hQ4 h3
  have packCommon (hc : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=B51ThreeCommon.commonTriples) :
      ((triples7 K).map (fun w=>physicalTripleMask w V)).Perm B51ThreeCommon.commonTriples := by
    rw [hXYZ]
    exact List.Perm.of_eq hc
  have out0 (i : Nat) (hi : i∈([7,8,9] : List Nat)) : degreeCountOn K (label V i) 3=0 := by
    rcases hModel with ⟨_,hCM⟩|⟨_,hLM⟩
    · exact actual_common_outsider_degree_zero hK hV hVL hVN (packCommon hCM) hi
    · exact actual_loose_outsider_degree_zero hK hV hVL hVN hXYZ hLM (List.mem_cons_of_mem 6 hi)
  let O := ([7,8,9] : List Nat).map (label V)
  have hON : O.Nodup := by
    change (([7,8,9] : List Nat).map (label V)).Pairwise (·≠·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (by decide : ([7,8,9] : List Nat).Nodup)
    intro u v hu hv hn hh
    have hu' := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) u hu
    have hv' := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) v hv
    have eqU : codeIdx V (label V u)=u := idx_label hVN (hVL ▸ hu')
    have eqV : codeIdx V (label V v)=v := idx_label hVN (hVL ▸ hv')
    exact hn (eqU.symm.trans ((congrArg (codeIdx V) hh).trans eqV))
  have hMin (j : List Nat) (hj : j∈H.star a) : 2≤twoHits K j := by
    have hs : O⊆(RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)).support := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      have hi10 := (by decide : ∀ k∈([7,8,9] : List Nat),k<10) i hi
      exact hOut _ (hV.subset (label_mem (hVL ▸ hi10))) (out0 i hi) j hj
    have hh := hON.length_le_of_subset hs
    rw [Matching.support_length,RT_outer_matching_length] at hh
    change 3≤2*twoHits K j at hh
    omega
  have hMaxLen (l : List Nat) (hl : l∈H.star a) : twoHits K l≤5 := by
    have hp := physicalHole_label_count hH hK hSub (RT_star_anchor_outer ha hl)
    change K.m=10 at hmK
    change (physicalHoleList K l).length+2*twoHits K l=K.m at hp
    omega
  refine ⟨a,ha,hFree,hPair,?_⟩
  intro j hj
  by_cases hJ : 3≤twoHits K j
  · exact hJ
  have hmin := hMin j hj
  have hj2 : twoHits K j=2 := by omega
  have hStarLen := (RT_star_len H a).trans (hQ.1 a ha).2
  have hRestLen : ((H.star a).erase j).length=3 := by rw [List.length_erase_of_mem hj,hStarLen]
  obtain ⟨e,f,g,hRest⟩ := list_of_length_three ((H.star a).erase j) hRestLen
  have hP : (H.star a).Perm [e,f,g,j] := by
    have h := List.perm_cons_erase hj
    rw [hRest] at h
    exact h.trans (List.perm_append_comm (l₁:=[j]) (l₂:=[e,f,g]))
  have he : e∈H.star a := hP.symm.subset (by simp)
  have hf : f∈H.star a := hP.symm.subset (by simp)
  have hg : g∈H.star a := hP.symm.subset (by simp)
  have hN : ([e,f,g,j] : List (List Nat)).Nodup := hP.nodup_iff.mp (List.filter_sublist.nodup hH.2.1)
  have hBoundE := hMaxLen e he
  have hBoundF := hMaxLen f hf
  have hBoundG := hMaxLen g hg
  have hSum := RT_perm_nat_sum (hP.map (twoHits K))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hSum
  change 16≤((H.star a).map (twoHits K)).sum at hPair
  have hProfile : (twoHits K e=5 ∧ twoHits K f=5 ∧ twoHits K g=5) ∨
      (twoHits K e=4 ∧ twoHits K f=5 ∧ twoHits K g=5) ∨
      (twoHits K e=5 ∧ twoHits K f=4 ∧ twoHits K g=5) ∨
      (twoHits K e=5 ∧ twoHits K f=5 ∧ twoHits K g=4) := by omega
  have exclude555 (hE : twoHits K e=5) (hF : twoHits K f=5) (hG : twoHits K g=5) : False := by
    rcases hModel with ⟨_,hCM⟩|⟨_,hLM⟩
    · exact actual_common_5552_checked hH ht hm hQ hQ4 ha he hf hg hj hN hE hF hG hj2
        hFree hV (packCommon hCM)
    · exact actual_loose_5552_checked hH ht hm hQ hQ4 ha he hf hg hj hN hE hF hG hj2
        hFree hV hXYZ hLM
  have exclude554 {s t u : List Nat} (hs : s∈H.star a) (ht' : t∈H.star a) (hu : u∈H.star a)
      (hn : ([s,t,u,j] : List (List Nat)).Nodup)
      (hS : twoHits K s=5) (hT : twoHits K t=5) (hU : twoHits K u=4) : False := by
    rcases hModel with ⟨_,hCM⟩|⟨_,hLM⟩
    · exact actual_common_5542_checked hH ht hm hQ hQ4 ha hs ht' hu hj hn hS hT hU hj2
        hFree hV (packCommon hCM)
    · exact actual_loose_5542_checked hH ht hm hQ hQ4 ha hs ht' hu hj hn hS hT hU hj2
        hFree hV hXYZ hLM
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  rcases hProfile with ⟨hE,hF,hG⟩|⟨hE,hF,hG⟩|⟨hE,hF,hG⟩|⟨hE,hF,hG⟩
  · exact False.elim (exclude555 hE hF hG)
  · exact False.elim (exclude554 hf hg he (by simp [hfg,hfj,hef.symm,heg.symm,hgj,hej]) hF hG hE)
  · exact False.elim (exclude554 he hg hf (by simp [heg,hef,hej,hfg.symm,hgj,hfj]) hE hG hF)
  · exact False.elim (exclude554 he hf hg hN hE hF hG)

#print axioms actual_t3_three_choose_star_without_size_two
end ShanRankNineArithmetic.B51Geometry
