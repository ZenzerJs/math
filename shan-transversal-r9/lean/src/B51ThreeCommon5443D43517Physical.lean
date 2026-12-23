import B51ThreeCommon5443D303365Transport
import B51ThreeCommon5443D43517Numeric
import B51ThreeCommon5443D461765Physical
import B51ThreeCommon5443D153365Physical
set_option autoImplicit false
set_option maxHeartbeats 900000
macro "b51ThreeCommon5443D17Priv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "DQ17_at_most_one_common" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.at_most_one_common
local notation "DQ17_star_iff" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "DQ17_outer_point_info" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B50Common.outer_point_info
local notation "DQ17_outerMatching" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "DQ17_outer_matching_length" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "DQ17_star_anchor_outer" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "DQ17_outer_matching_separated" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "DQ17_outer_support_subset" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "DQ17_degree_point_count_identity" => b51ThreeCommon5443D17Priv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace B51ThreeCommon
theorem d17Hue_distinct :
    (d17Hue.map Prod.fst).all (fun r=> !((d46Hue.map Prod.fst).contains r ||
       (d43Hue.map Prod.fst).contains r || d43ReverseCanonical.contains r ||
       (d80Hue.map Prod.fst).contains r || d80ReverseCanonical.contains r ||
       (d65Hue.map Prod.fst).contains r ||
      (d33Hue.map Prod.fst).contains r || d33ReverseHue.contains r ||
      (d15Hue.map Prod.fst).contains r || d15ReverseHue.contains r ||
      (c5443Hue.map Prod.fst).contains r))=true := by decide +kernel
theorem d17Hue_self_swapped :
    ((d17Hue.map Prod.fst).map d15Reverse).Perm (d17Hue.map Prod.fst) := by decide +kernel
#print axioms d17Hue_self_swapped
#print axioms d17Hue_distinct
end B51ThreeCommon

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon


theorem actual_common_5443_descriptor_43_5_17_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h3j : twoHits (clear H Q) j=3)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    (hHueU : physical5443HoleCodes (clear H Q) U j f g ∈ d17Hue.map Prod.fst) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  change K.edges.length=10 at hmK
  let A := DQ17_outerMatching hH hK hSub e (DQ17_star_anchor_outer ha he)
  let S := DQ17_outerMatching hH hK hSub j (DQ17_star_anchor_outer ha hj)
  let N := DQ17_outerMatching hH hK hSub f (DQ17_star_anchor_outer ha hf)
  let M := DQ17_outerMatching hH hK hSub g (DQ17_star_anchor_outer ha hg)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  have hS {V : List (List Nat)} (hV : V.Perm K.edges) {l : List Nat} (hl : l∈outsideLines H K) :
      (DQ17_outerMatching hH hK hSub l hl).support⊆V :=
    fun _ hx=>hV.symm.subset (DQ17_outer_support_subset hH hK hSub hl hx)
  have nice {V : List (List Nat)} (hV : V.Perm K.edges) :
      V.Nodup ∧ V.length=10 := ⟨hV.nodup_iff.mpr hK.2.1,hV.length_eq.trans hmK⟩
  have ap {V : List (List Nat)} (hV : V.Perm K.edges) {u v : List Nat}
      (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) {E F : List Nat}
      (hE : represents V (DQ17_outerMatching hH hK hSub u (DQ17_star_anchor_outer ha hu)) E)
      (hF : represents V (DQ17_outerMatching hH hK hSub v (DQ17_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS hV _) (hS hV _) hE hF (DQ17_outer_matching_separated hH ha hu hv hne)
  have mask {V : List (List Nat)} (hV : V.Perm K.edges)
      (hh : physical5443HoleCodes K V j f g=d17Canon) :
      physicalLabelSetMask V (physicalHoleList K j)=43 ∧
      physicalLabelSetMask V (physicalHoleList K f)=5 ∧
      physicalLabelSetMask V (physicalHoleList K g)=17 := by
    simpa only [physical5443HoleCodes,d17Canon,List.cons.injEq,and_true] using hh
  obtain ⟨P₀,hP₀,hMove₀,hNorm₀⟩ := d17Hue_normalize hHueU
  let V₀ := reordered U P₀
  obtain ⟨hV₀,hMask₀⟩ := common5444_relabel hK hmK hU hMaskU hP₀ hMove₀
  have hHue₀ : physical5443HoleCodes K V₀ j f g=d17Canon :=
    (physical5443HoleCodes_move K (nice hU).1 (nice hU).2 hP₀ j f g).trans hNorm₀
  obtain ⟨SR,hSR,rSR⟩ := common5543_short_from_physical hH ht hm hQ hQ4 ha hj h3j hFree hV₀ hMask₀
  have hhSR := (matchHoleCode_actual hH hK hSub _ hV₀ (nice hV₀).2 rSR).trans (mask hV₀ hHue₀).1
  have hs30 : SR∈c5443Short 43 := List.mem_filter.mpr ⟨hSR,beq_iff_eq.mpr hhSR⟩
  obtain ⟨T,P₁,hT,hP₁,hMove₁,hFix₁,hSame₁⟩ := d17_short_normalize hs30
  let V₁ := reordered V₀ P₁
  obtain ⟨hV₁,hMask₁⟩ := common5444_relabel hK hmK hV₀ hMask₀ hP₁ hMove₁
  have hHue₁ : physical5443HoleCodes K V₁ j f g=d17Canon := by
    rw [show V₁=reordered V₀ P₁ from rfl,
      physical5443HoleCodes_move K (nice hV₀).1 (nice hV₀).2 hP₁,hHue₀,hFix₁]
  have rS₁ : represents V₁ S T :=
    transport_rep (reorder_rep (nice hV₀).1 (nice hV₀).2 hP₁ (hS hV₀ _) rSR) hSame₁
  obtain ⟨NR,hNR,rNR⟩ := common5543_near_from_physical hH ht hm hQ hQ4 ha hf h4f hFree hV₁ hMask₁
  have hhNR := (matchHoleCode_actual hH hK hSub _ hV₁ (nice hV₁).2 rNR).trans (mask hV₁ hHue₁).2.1
  have hn33 : NR∈d17N1 T := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hNR,beq_iff_eq.mpr hhNR⟩,
    ap hV₁ hj hf hfj.symm rS₁ rNR⟩
  obtain ⟨R,P₂,hR,hP₂,hMove₂,hFix₂,hSameS,hSameN⟩ := d17_near_normalize hT hn33
  let V := reordered V₁ P₂
  obtain ⟨hV,hMaskV⟩ := common5444_relabel hK hmK hV₁ hMask₁ hP₂ hMove₂
  have hHueV : physical5443HoleCodes K V j f g=d17Canon := by
    rw [show V=reordered V₁ P₂ from rfl,
      physical5443HoleCodes_move K (nice hV₁).1 (nice hV₁).2 hP₂,hHue₁,hFix₂]
  have rS : represents V S T :=
    transport_rep (reorder_rep (nice hV₁).1 (nice hV₁).2 hP₂ (hS hV₁ _) rS₁) hSameS
  have rN : represents V N R :=
    transport_rep (reorder_rep (nice hV₁).1 (nice hV₁).2 hP₂ (hS hV₁ _) rNR) hSameN
  obtain ⟨MR,hMR,rM⟩ := common5543_near_from_physical hH ht hm hQ hQ4 ha hg h4g hFree hV hMaskV
  have hhMR := (matchHoleCode_actual hH hK hSub _ hV (nice hV).2 rM).trans (mask hV hHueV).2.2
  obtain ⟨AR,hAR,rA⟩ := physical_enumeration (nice hV).1 (nice hV).2 (hS hV (DQ17_star_anchor_outer ha he))
    ((DQ17_outer_matching_length hH hK hSub _).trans h5e)
  have no3 {u v w : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hw : w∈H.star a)
      (hn : ([u,v,w] : List (List Nat)).Nodup) {E F G : List Nat}
      (hE : represents V (DQ17_outerMatching hH hK hSub u (DQ17_star_anchor_outer ha hu)) E)
      (hF : represents V (DQ17_outerMatching hH hK hSub v (DQ17_star_anchor_outer ha hv)) F)
      (hG : represents V (DQ17_outerMatching hH hK hSub w (DQ17_star_anchor_outer ha hw)) G) :
      commonRainbowThree E F G=false :=
    actual_three_links_no_common_rainbow hH ht hm hQ hQ4 ha hu hv hw hn hV hMaskV hE hF hG
  have hnFull : AR∈common5533Full T R := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨hAR,Bool.and_eq_true_iff.mpr ⟨actual_common_pair_avoids_triples hH ha he hV hMaskV rA,rfl⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ap hV hj he hej.symm rS rA,ap hV hf he hef.symm rN rA⟩,?_⟩⟩
    simp [no3 hj hf he (by simp [hfj.symm,hej.symm,hef.symm]) rS rN rA]
  have hm2 : MR∈d17N2 T R := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hMR,beq_iff_eq.mpr hhMR⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ap hV hj hg hgj.symm rS rM,ap hV hf hg hfg rN rM⟩,?_⟩⟩
    simp [no3 hj hf hg (by simp [hfj.symm,hgj.symm,hfg]) rS rN rM]
  have hRainbow := d17Numeric hT hR hm2 hnFull (ap hV he hg heg rA rM)
    (no3 hj hg he (by simp [hgj.symm,hej.symm,heg.symm]) rS rM rA)
    (no3 hf hg he (by simp [hfg,hef.symm,heg.symm]) rN rM rA)
  have hNN : ([e,j,f,g] : List (List Nat)).Nodup := by simp [hef,heg,hej,hfg,hfj.symm,hgj.symm]
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hj hf hg hNN
    (pin_rainbow_lift (hS hV _) (hS hV _) (hS hV _) (hS hV _) rA rS rN rM hRainbow)

#print axioms actual_common_5443_descriptor_43_5_17_checked
end ShanRankNineArithmetic.B51Geometry
