import B51ThreeLoose5542Numeric
import B51ThreeLoose5552Physical
set_option autoImplicit false
set_option maxHeartbeats 5000000
macro "b51NearPriv% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "RT_outerMatching" => b51NearPriv% ShanRankNineArithmetic.B50Common.outerMatching
local notation "RT_outer_matching_length" => b51NearPriv% ShanRankNineArithmetic.B50Common.outer_matching_length
local notation "RT_star_anchor_outer" => b51NearPriv% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "RT_outer_matching_separated" => b51NearPriv% ShanRankNineArithmetic.B50Common.outer_matching_separated
local notation "RT_outer_support_subset" => b51NearPriv% ShanRankNineArithmetic.B51Geometry.outer_support_subset
local notation "RT_degree_point_count_identity" => b51NearPriv% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity

namespace ShanRankNineArithmetic.B51Geometry
open LoFaroGeometry B50Common RainbowB49 B51Zero B51ThreeLoose

theorem loose_physical_label_load {K : Hypergraph} (hK : K.Valid)
    {V : List (List Nat)} (hV : V.Perm K.edges) (hLen : V.length=10) (hN : V.Nodup)
    {x y z : Nat} (hXYZ : triples7 K=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples)
    {i : Nat} (hi : i<10) :
    degreeCountOn K (label V i) 3 =
      (if (7:Nat).testBit i then 1 else 0)+(if (25:Nat).testBit i then 1 else 0)+(if (42:Nat).testBit i then 1 else 0) := by
  have hiV : i<V.length := hLen ▸ hi
  have hw := label_mem (U:=V) hiV
  have hI : V.idxOf (label V i)=i := (physical_and_matching_indices_agree V _).trans (idx_label hN hiV)
  have hEq : physicalTripleMask x V=7 ∧ physicalTripleMask y V=25 ∧ physicalTripleMask z V=42 := by
    simpa [looseTriples] using hMasks
  have bit (p m : Nat) (hp : physicalTripleMask p V=m) :
      decide (p∈label V i)=m.testBit i := by
    have hh := physicalTripleMask_indexed_label p V hw
    rw [hp,hI] at hh
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hh.symm
  rw [RT_degree_point_count_identity hK hK (fun _ h=>h) 3 (by decide) (hV.subset hw)]
  change (triples7 K).countP (fun p=>decide (p∈label V i))=_
  rw [hXYZ]
  simp only [List.countP_cons,List.countP_nil,bit x 7 hEq.1,bit y 25 hEq.2.1,bit z 42 hEq.2.2]
  omega

theorem represented_support_index_hit {V : List (List Nat)} (hN : V.Nodup) {i : Nat}
    (hi : i<V.length) {M : Matching (List Nat)} (hs : M.support⊆V)
    {E : List Nat} (hE : represents V M E) (hSup : label V i∈M.support) :
    E.any (hit i)=true := by
  let w := label V i
  have hw : w∈V := label_mem hi
  obtain ⟨v,hM⟩ := mate_exists hSup
  have hv := hs (mate_support hM).2
  have hidx : codeIdx V w=i := idx_label hN hi
  have hwv : w≠v := by
    obtain ⟨_,_,_,_,h⟩ := hM
    exact h
  have hI : i≠codeIdx V v := fun h=>hwv (ix_inj hw hv (hidx.trans h))
  apply List.any_eq_true.mpr
  refine ⟨2^i+2^(codeIdx V v),?_,pair_hit hI⟩
  rw [←hidx]
  exact (hE _).mpr ⟨w,v,hM,rfl⟩

theorem actual_loose_5542_checked
    {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {e f g j : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hg : g∈H.star a) (hj : j∈H.star a)
    (hN : ([e,f,g,j] : List (List Nat)).Nodup)
    (h5e : twoHits (clear H Q) e=5) (h5f : twoHits (clear H Q) f=5)
    (h4g : twoHits (clear H Q) g=4) (h2j : twoHits (clear H Q) j=2)
    (hFree : ∀ e∈H.star a,threeHits (clear H Q) e=0)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    {x y z : Nat} (hXYZ : triples7 (clear H Q)=[x,y,z])
    (hMasks : [physicalTripleMask x V,physicalTripleMask y V,physicalTripleMask z V]=looseTriples) : False := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let hSub := (clear_edges_sublist H Q).subset
  have hVN := hV.nodup_iff.mpr hK.2.1
  change K.edges.length=10 at hmK
  have hVL := hV.length_eq.trans hmK
  let A := RT_outerMatching hH hK hSub e (RT_star_anchor_outer ha he)
  let B := RT_outerMatching hH hK hSub f (RT_star_anchor_outer ha hf)
  let C := RT_outerMatching hH hK hSub g (RT_star_anchor_outer ha hg)
  let D := RT_outerMatching hH hK hSub j (RT_star_anchor_outer ha hj)
  have hS {l : List Nat} (hl : l∈outsideLines H K) :
      (RT_outerMatching hH hK hSub l hl).support ⊆ V := fun _ hx=>hV.symm.subset (RT_outer_support_subset hH hK hSub hl hx)
  obtain ⟨EA,hEA,rA⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha he))
    ((RT_outer_matching_length hH hK hSub _).trans h5e)
  obtain ⟨EB,hEB,rB⟩ := physical_enumeration hVN hVL (hS (RT_star_anchor_outer ha hf))
    ((RT_outer_matching_length hH hK hSub _).trans h5f)
  obtain ⟨EC,hEC,rC⟩ := physical_near_enumeration hVN hVL (hS (RT_star_anchor_outer ha hg))
    ((RT_outer_matching_length hH hK hSub _).trans h4g)
  let ED := D.blocks.map (edgeMask V)
  have rD : represents V D ED := represented_by_blocks V D
  have h2 : ED.length=2 := by
    rw [List.length_map]
    exact (RT_outer_matching_length hH hK hSub _).trans h2j
  have hOut {l : List Nat} (hl : l∈H.star a) {i : Nat} (hi : i∈([6,7,8,9] : List Nat)) :
      label V i∈(RT_outerMatching hH hK hSub l (RT_star_anchor_outer ha hl)).support := by
    have hiB := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) i hi
    have hiV : i<V.length := hVL ▸ hiB
    let w := label V i
    have hw : w∈V := label_mem hiV
    have hwK := hV.subset hw
    have hzero := actual_loose_outsider_degree_zero hK hV hVL hVN hXYZ hMasks hi
    apply (outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hl) hwK).mpr
    intro hHole
    have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
    have hmem : l∈anchorHoleLines H K a w := List.mem_filter.mpr ⟨hl,(List.mem_filter.mp hHole).2⟩
    have hpos := List.length_pos_of_mem hmem
    change degreeCountOn K w 3=0 at hzero
    change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
    omega
  have hDcov : coversOutside4 ED=true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hiB := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) i hi
    exact represented_support_index_hit hVN (hVL ▸ hiB) (hS (RT_star_anchor_outer ha hj)) rD (hOut hj hi)
  obtain ⟨p,q,hED⟩ := pair_list h2
  have hPair : ED⊆B51Zero.pairs := represented_masks_in_pairs hVL (hS (RT_star_anchor_outer ha hj)) rD
  have hSep : ED.Pairwise (fun p q=>sep p q=true) := matching_edgeMasks_separate (hS (RT_star_anchor_outer ha hj))
  rw [hED] at hDcov hPair hSep
  have hpq := (List.pairwise_cons.mp hSep).1 q (by simp)
  obtain ⟨FD,hFD,hFDperm⟩ := classifyOutside2_pair_masks (p:=p) (q:=q) (hPair (by simp)) (hPair (by simp)) hpq hDcov
  have hPD := (List.Perm.of_eq hED).trans hFDperm
  have rFD : represents V D FD := fun d=> (hPD.mem_iff.symm).trans (rD d)
  have hN₁ := (List.nodup_cons.mp hN).1
  have hN₂ := (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
  have hN₃ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hN).2).2).1
  have hef : e≠f := fun eq=>hN₁ (by simp [eq])
  have heg : e≠g := fun eq=>hN₁ (by simp [eq])
  have hej : e≠j := fun eq=>hN₁ (by simp [eq])
  have hfg : f≠g := fun eq=>hN₂ (by simp [eq])
  have hfj : f≠j := fun eq=>hN₂ (by simp [eq])
  have hgj : g≠j := fun eq=>hN₃ (by simp [eq])
  let O := ([6,7,8,9] : List Nat).map (label V)
  have hO : O.Nodup := by
    change (([6,7,8,9] : List Nat).map (label V)).Pairwise (·≠·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (by decide : ([6,7,8,9] : List Nat).Nodup)
    intro u v hu hv hn hh
    have hu' := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) u hu
    have hv' := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) v hv
    have eqU : codeIdx V (label V u)=u := idx_label hVN (hVL ▸ hu')
    have eqV : codeIdx V (label V v)=v := idx_label hVN (hVL ▸ hv')
    exact hn (eqU.symm.trans ((congrArg (codeIdx V) hh).trans eqV))
  have hOD : O⊆D.support := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact hOut hj hi
  have hO_len : O.length=4 := rfl
  have hD_len : D.support.length=4 := by
    rw [Matching.support_length]
    have hDL : D.blocks.length=2 := (RT_outer_matching_length hH hK hSub _).trans h2j
    rw [hDL]
  have hDout {w : List Nat} (hw : w∈D.support) : w∈O := by
    apply Classical.byContradiction
    intro hn
    have hNd : (w::O).Nodup := List.nodup_cons.mpr ⟨hn,hO⟩
    have hs : w::O⊆D.support := fun t ht=>(List.mem_cons.mp ht).elim (fun e=>e ▸ hw) (fun h=>hOD h)
    have hh := hNd.length_le_of_subset hs
    rw [List.length_cons,hO_len,hD_len] at hh
    omega
  have hCcov (i : Nat) (hi : i∈looseNearRequired) : label V i∈C.support := by
    change i∈([2,4,5] : List Nat)++[6,7,8,9] at hi
    rcases List.mem_append.mp hi with hI|hI
    · have hiB := (by decide : ∀ k∈([2,4,5] : List Nat),k<10) i hI
      have hiV : i<V.length := hVL ▸ hiB
      let w := label V i
      have hw : w∈V := label_mem hiV
      have hwK := hV.subset hw
      have hNotD : w∉D.support := by
        intro hh
        obtain ⟨k,hk,hkw⟩ := List.mem_map.mp (hDout hh)
        have hkB := (by decide : ∀ k∈([6,7,8,9] : List Nat),k<10) k hk
        have hki : k=i := (idx_label hVN (hVL ▸ hkB)).symm.trans
          ((congrArg (codeIdx V) hkw).trans (idx_label hVN hiV))
        rw [hki] at hk
        have hContra := (by decide : ∀ k∈([2,4,5] : List Nat),k∉([6,7,8,9] : List Nat)) i hI
        exact hContra hk
      apply Classical.byContradiction
      intro hNotC
      have hholeC : w∈physicalHoleList K g := by
        apply Classical.byContradiction
        intro hh
        exact hNotC ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hg) hwK).mpr hh)
      have hholeD : w∈physicalHoleList K j := by
        apply Classical.byContradiction
        intro hh
        exact hNotD ((outer_support_iff_not_physical_hole hH hK hSub (RT_star_anchor_outer ha hj) hwK).mpr hh)
      have hTwo : ([g,j] : List (List Nat))⊆anchorHoleLines H K a w := by
        intro t ht'
        have heq : t=g∨t=j := by simpa using ht'
        rcases heq with rfl|rfl
        · exact List.mem_filter.mpr ⟨hg,(List.mem_filter.mp hholeC).2⟩
        · exact List.mem_filter.mpr ⟨hj,(List.mem_filter.mp hholeD).2⟩
      have hTwoN : ([g,j] : List (List Nat)).Nodup := by simp [hgj]
      have hTwoL := hTwoN.length_le_of_subset hTwo
      have hCap := lift_free_anchor_holes_pointwise_cap hH ht hm hQ hQ4 ha hFree hwK
      have hl := loose_physical_label_load hK hV hVL hVN hXYZ hMasks hiB
      have hv := (by decide +kernel : ∀ k∈([2,4,5] : List Nat),
        (if (7:Nat).testBit k then 1 else 0)+(if (25:Nat).testBit k then 1 else 0)+(if (42:Nat).testBit k then 1 else 0)=1) i hI
      rw [hv] at hl
      change degreeCountOn K w 3=1 at hl
      change (anchorHoleLines H K a w).length≤degreeCountOn K w 3 at hCap
      change 2≤(anchorHoleLines H K a w).length at hTwoL
      omega
    · exact hOut hg hI
  have sepM {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v) :
      EdgeSeparate (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu))
        (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) := RT_outer_matching_separated hH ha hu hv hne
  have ap {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a) (hne : u≠v)
      {E F : List Nat}
      (hE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (hF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      looseApart E F=true :=
    represented_loose_apart (hS _) (hS _) hE hF (sepM hu hv hne)
  have mem {u : List Nat} (hu : u∈H.star a) (hju : j≠u)
      {E : List Nat} (hE : E∈matchings 5 (List.range 10))
      (rE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E) :
      E∈looseCandidates FD := by
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hE,?_⟩,ap hj hu hju rFD rE⟩
    exact actual_loose_pair_avoids_triples hH ha hu hV hXYZ hMasks rE
  have compat {u v : List Nat} (hu : u∈H.star a) (hv : v∈H.star a)
      (hju : j≠u) (hjv : j≠v) (huv : u≠v) {E F : List Nat}
      (rE : represents V (RT_outerMatching hH hK hSub u (RT_star_anchor_outer ha hu)) E)
      (rF : represents V (RT_outerMatching hH hK hSub v (RT_star_anchor_outer ha hv)) F) :
      ArrowCompatible FD E F := ⟨ap hu hv huv rE rF,actual_three_links_no_loose_rainbow hH ht hm hQ hQ4 ha hj hu hv
        (by simp [hju,hjv,huv]) hV hXYZ hMasks rFD rE rF⟩
  have hCnum : EC∈looseNearCandidates FD := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨hEC,?_⟩,ap hj hg hgj.symm rFD rC⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨actual_loose_pair_avoids_triples hH ha hg hV hXYZ hMasks rC,List.all_eq_true.mpr ?_⟩
    intro i hi
    have hiB := (by decide +kernel : ∀ k∈looseNearRequired,k<10) i hi
    exact represented_support_index_hit hVN (hVL ▸ hiB) (hS (RT_star_anchor_outer ha hg)) rC (hCcov i hi)
  have hEa := mem he hej.symm hEA rA
  have hEb := mem hf hfj.symm hEB rB
  have hAB := compat he hf hej.symm hfj.symm hef rA rB
  have hAC := compat he hg hej.symm hgj.symm heg rA rC
  have hBC := compat hf hg hfj.symm hgj.symm hfg rB rC
  cases hColA : looseColor EA with
  | false =>
    have hNe := looseColor_of_compatible hFD hEa hEb hAB
    have hColB : looseColor EB=true := by
      cases hB' : looseColor EB
      · exact False.elim (hNe (hColA.trans hB'.symm))
      · rfl
    have hR := actual_three_links_no_loose_rainbow hH ht hm hQ hQ4 ha hf he hg
      (by simp [hef.symm,hfg,heg]) hV hXYZ hMasks rB rA rC
    exact loose5542_numeric_excluded_high hFD hEb hEa hColB hCnum
      (compat hf he hfj.symm hej.symm hef.symm rB rA) hBC hAC hR
  | true =>
    have hR := actual_three_links_no_loose_rainbow hH ht hm hQ hQ4 ha he hf hg
      (by simp [hef,heg,hfg]) hV hXYZ hMasks rA rB rC
    exact loose5542_numeric_excluded_high hFD hEa hEb hColA hCnum hAB hAC hBC hR

#print axioms loose_physical_label_load
#print axioms represented_support_index_hit
#print axioms actual_loose_5542_checked
end ShanRankNineArithmetic.B51Geometry
