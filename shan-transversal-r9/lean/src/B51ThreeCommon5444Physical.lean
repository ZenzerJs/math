import B51ThreeCommon5444PhysicalCore
import B51ThreeCommon5444Numeric
set_option autoImplicit false
set_option maxHeartbeats 1200000
macro "b51ThreeCommonPinEndPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "CP_outerMatching" => b51ThreeCommonPinEndPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "CP_outer_matching_length" => b51ThreeCommonPinEndPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "CP_star_anchor_outer" => b51ThreeCommonPinEndPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "CP_outer_matching_separated" => b51ThreeCommonPinEndPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "CP_outer_support_subset" => b51ThreeCommonPinEndPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose B51ThreeCommon


theorem actual_common_5444_center_pin_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g d : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hd : d∈H.star a)
    (hN : ([e,f,g,d] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h4f : twoHits (clear H Q) f=4)
    (h4g : twoHits (clear H Q) g=4) (h4d : twoHits (clear H Q) d=4)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {U : List (List Nat)} (hU : U.Perm (clear H Q).edges)
    (hMaskU : ((triples7 (clear H Q)).map (fun w=>physicalTripleMask w U)).Perm commonTriples)
    (hShared : ∃ w, w∈physicalHoleList (clear H Q) f ∧ w∈physicalHoleList (clear H Q) g ∧
      w∈physicalHoleList (clear H Q) d) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  change K.edges.length=10 at hmK
  let A := CP_outerMatching hH hK hSub e (CP_star_anchor_outer ha he)
  let B := CP_outerMatching hH hK hSub f (CP_star_anchor_outer ha hf)
  let C := CP_outerMatching hH hK hSub g (CP_star_anchor_outer ha hg)
  let D := CP_outerMatching hH hK hSub d (CP_star_anchor_outer ha hd)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hed : e≠d := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfd : f≠d := fun eq=>hN₂ (by simp [eq])
  have hgd : g≠d := fun eq=>hN₃ (by simp [eq])
  have hS {V : List (List Nat)} (hV : V.Perm K.edges) {l : List Nat} (hl : l∈outsideLines H K) :
      (CP_outerMatching hH hK hSub l hl).support⊆V :=
    fun _ hx=>hV.symm.subset (CP_outer_support_subset hH hK hSub hl hx)
  have nice {V : List (List Nat)} (hV : V.Perm K.edges) :
      V.Nodup ∧ V.length=10 := ⟨hV.nodup_iff.mpr hK.2.1,hV.length_eq.trans hmK⟩
  have ap {V : List (List Nat)} (hV : V.Perm K.edges) {u v : List Nat}
      (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) {E F : List Nat}
      (hE : represents V (CP_outerMatching hH hK hSub u (CP_star_anchor_outer ha hu)) E)
      (hF : represents V (CP_outerMatching hH hK hSub v (CP_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS hV _) (hS hV _) hE hF (CP_outer_matching_separated hH ha hu hv hne)
  obtain ⟨A0,hA0,rA0⟩ := physical_enumeration (nice hU).1 (nice hU).2 (hS hU (CP_star_anchor_outer ha he))
    ((CP_outer_matching_length hH hK hSub _).trans h5e)
  have hA0' : A0∈pinFull := List.mem_filter.mpr ⟨hA0,Bool.and_eq_true_iff.mpr
    ⟨actual_common_pair_avoids_triples hH ha he hU hMaskU rA0,rfl⟩⟩
  obtain ⟨AR,P,hAR,hP,hMove,hSame⟩ := pinFirst_normalize hA0'
  let V := reordered U P
  obtain ⟨hV,hMaskV⟩ := common5444_relabel hK hmK hU hMaskU hP hMove
  have rAV : represents V A AR :=
    transport_rep (reorder_rep (nice hU).1 (nice hU).2 hP (hS hU _) rA0) hSame
  obtain ⟨w,hHoleF,hHoleG,hHoleD⟩ := hShared
  have hCenterV := common5444_shared_hole_is_center hH ht hm hQ hQ4 ha hf hg hd
    (List.nodup_cons.mp hN).2 hFree hV hMaskV hHoleF hHoleG hHoleD
  obtain ⟨B0,hB0,rB0⟩ := common5444_near_from_physical hH ht hm hQ hQ4 ha hf h4f hFree hV hMaskV
    (hCenterV.symm ▸ hHoleF)
  have hB0' : B0∈pinSecondPool AR := List.mem_filter.mpr ⟨hB0,ap hV he hf hef rAV rB0⟩
  obtain ⟨BR,P',hBR,hP',hMove',hSameA,hSameB⟩ := pinSecond_normalize hAR hB0'
  let X := reordered V P'
  obtain ⟨hX,hMaskX⟩ := common5444_relabel hK hmK hV hMaskV hP' hMove'
  have rA : represents X A AR :=
    transport_rep (reorder_rep (nice hV).1 (nice hV).2 hP' (hS hV _) rAV) hSameA
  have rB : represents X B BR :=
    transport_rep (reorder_rep (nice hV).1 (nice hV).2 hP' (hS hV _) rB0) hSameB
  have hCenterX := common5444_shared_hole_is_center hH ht hm hQ hQ4 ha hf hg hd
    (List.nodup_cons.mp hN).2 hFree hX hMaskX hHoleF hHoleG hHoleD
  obtain ⟨C0,hC0,rC0⟩ := common5444_near_from_physical hH ht hm hQ hQ4 ha hg h4g hFree hX hMaskX
    (hCenterX.symm ▸ hHoleG)
  obtain ⟨D0,hD0,rD0⟩ := common5444_near_from_physical hH ht hm hQ hQ4 ha hd h4d hFree hX hMaskX
    (hCenterX.symm ▸ hHoleD)
  have cov {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) {E F : List Nat}
      (hE : represents X (CP_outerMatching hH hK hSub u (CP_star_anchor_outer ha hu)) E)
      (hF : represents X (CP_outerMatching hH hK hSub v (CP_star_anchor_outer ha hv)) F) :
      B51ThreeCommon.outsideLeafCover E F=true :=
    common5444_leaf_cover hH ht hm hQ hQ4 ha hu hv hne hFree hX hMaskX hE hF
  have no3 {u v w : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hw : w∈H.star a)
      (hn : ([u,v,w] : List (List Nat)).Nodup) {E F G : List Nat}
      (hE : represents X (CP_outerMatching hH hK hSub u (CP_star_anchor_outer ha hu)) E)
      (hF : represents X (CP_outerMatching hH hK hSub v (CP_star_anchor_outer ha hv)) F)
      (hG : represents X (CP_outerMatching hH hK hSub w (CP_star_anchor_outer ha hw)) G) :
      commonRainbowThree E F G=false :=
    actual_three_links_no_common_rainbow hH ht hm hQ hQ4 ha hu hv hw hn hX hMaskX hE hF hG
  obtain ⟨CR,DR,hCR,hDR,hTerm⟩ := pin_normalized_terminal hAR hBR hC0 hD0
    (ap hX he hg heg rA rC0) (ap hX he hd hed rA rD0) (ap hX hf hg hfg rB rC0)
    (ap hX hf hd hfd rB rD0) (ap hX hg hd hgd rC0 rD0)
    (cov hf hg hfg rB rC0) (cov hf hd hfd rB rD0) (cov hg hd hgd rC0 rD0)
    (no3 he hf hg (by simp [hef,heg,hfg]) rA rB rC0)
    (no3 he hf hd (by simp [hef,hed,hfd]) rA rB rD0)
  have rC := transport_rep rC0 hCR
  have rD := transport_rep rD0 hDR
  have nACD := no3 he hg hd (by simp [heg,hed,hgd]) rA rC rD
  have nBCD := no3 hf hg hd (by simp [hfg,hfd,hgd]) rB rC rD
  have hR : pinRainbow AR BR CR DR=true := by simpa [pinTerminal,nACD,nBCD] using hTerm
  exact no_outer_rainbow_in_anchor hH ht hm hQ hQ4 ha he hf hg hd hN
    (pin_rainbow_lift (hS hX _) (hS hX _) (hS hX _) (hS hX _) rA rB rC rD hR)
#print axioms actual_common_5444_center_pin_checked
end ShanRankNineArithmetic.B51Geometry
