import B51Four456AnchorTrace
set_option autoImplicit false
macro "qRainbow% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "qrPackedStars" => qRainbow% ShanRankNineArithmetic.B50Common.quad_stars_nodup
local notation "qrErase" => qRainbow% ShanRankNineArithmetic.B50Common.quad_erase_packing
local notation "qrPackN" => qRainbow% ShanRankNineArithmetic.B50Common.quad_packing_nodup
local notation "qrApart" => qRainbow% ShanRankNineArithmetic.B50Common.quad_packing_disjoint
local notation "qrCover" => qRainbow% ShanRankNineArithmetic.B50Common.picked_lines_cover_bound
local notation "qrStar" => qRainbow% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "qrStarLen" => qRainbow% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "qrOuter" => qRainbow% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "qrOutside" => qRainbow% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "qrConst" => qRainbow% ShanRankNineArithmetic.sum_map_const
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49

def sHits (S : List Nat) (e : List Nat) := S.any (fun x=>decide (x∈e))
theorem labelRange (V : List (List Nat)) :
    (List.range V.length).map (fun i=>V[i]?.getD [])=V := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

theorem physical_union_count (S : List Nat) (V : List (List Nat)) (hv : V.length=10) :
    bitsCovered (S.map (fun x=>physicalTripleMask x V)) = (V.filter (sHits S)).length := by
  rw [←List.countP_eq_length_filter]
  have hV : V.countP (sHits S)= (List.range V.length).countP ((sHits S) ∘ fun i=>V[i]?.getD []) := by
    rw [←List.countP_map,labelRange]
  rw [hV,bitsCovered,←hv]
  apply List.countP_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [hasBit,List.any_map,Function.comp_apply,List.getElem?_eq_getElem hi',Option.getD_some,sHits]
  simp only [List.any_eq_true,Function.comp_apply,physicalTripleMask_bit_at _ _ _ hi']

theorem anchor_cover_bound {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) {C : List (List Nat)}
    (hC : C.Nodup) (hCA : C⊆H.star a) (S : List Nat) (hS : S⊆H.vertices)
    (hHit : ∀ e∈C,∃ x∈S,x∈e) :
    9 ≤ (S.length+3) + ((26-(C.length+12+bitsCovered (S.map (fun x=>physicalTripleMask x V)))+1)/2) := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  let W := (Q.erase a).flatMap H.star
  let A := V.filter (sHits S)
  have hVN := hV.nodup_iff.mpr hK.2.1
  have hV10 := hV.length_eq.trans hmK
  have hW12 : W.length=12 := by
    rw [List.length_flatMap]
    have hs : ∀ b∈Q.erase a,(H.star b).length=4 :=
      fun b hb=>(qrStarLen H b).trans (hQ.1 b (List.mem_of_mem_erase hb)).2
    rw [List.map_congr_left hs,qrConst,List.length_erase_of_mem ha,hQ4]
  have hWN : W.Nodup := qrPackedStars hH (qrErase hQ a)
  have hB : (C++W).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hC,hWN,?_⟩
    intro e he f hf hh
    subst f
    obtain ⟨b,hb,heb⟩ := List.mem_flatMap.mp hf
    have hn : b≠a := ((qrPackN hQ).mem_erase_iff.mp hb).1
    have hh := qrApart hQ ha (List.mem_of_mem_erase hb) hn.symm
    exact hh e ((qrStar).mp (hCA he)).1 ((qrStar).mp (hCA he)).2 ((qrStar).mp heb).2
  have hOut (e : List Nat) (he : e∈C++W) : e∈H.edges ∧ e∉K.edges := by
    rcases List.mem_append.mp he with h|h
    · exact (qrOutside).mp (qrOuter ha (hCA h))
    · obtain ⟨b,hb,h'⟩ := List.mem_flatMap.mp h
      exact (qrOutside).mp (qrOuter (List.mem_of_mem_erase hb) h')
  have hA : A⊆K.edges := fun e he=>hV.subset (List.mem_filter.mp he).1
  have hN : ((C++W)++A).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨hB,List.filter_sublist.nodup hVN,fun _ he _ hf hh=>(hOut _ he).2 (hh ▸ hA hf)⟩
  have hSub : ((C++W)++A)⊆H.edges := fun _ he=>(List.mem_append.mp he).elim
    (fun h=>(hOut _ h).1) (fun h=>(clear_edges_sublist H Q).subset (hA h))
  have hS' : S++Q.erase a ⊆H.vertices := fun _ he=>(List.mem_append.mp he).elim
    (fun h=>hS h) (fun h=>(hQ.1 _ (List.mem_of_mem_erase h)).1)
  have hHit' : ∀ e∈((C++W)++A), ∃ x∈S++Q.erase a,x∈e := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨x,hx,hxe⟩ := hHit e h
        exact ⟨x,List.mem_append.mpr (Or.inl hx),hxe⟩
      · obtain ⟨b,hb,heb⟩ := List.mem_flatMap.mp h
        exact ⟨b,List.mem_append.mpr (Or.inr hb),((qrStar).mp heb).2⟩
    · obtain ⟨x,hx,hxe⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
      exact ⟨x,List.mem_append.mpr (Or.inl hx),decide_eq_true_eq.mp hxe⟩
  have hh := qrCover hH ht _ hS' hN hSub hHit'
  have hAl := physical_union_count S V hV10
  change bitsCovered (S.map (fun x=>physicalTripleMask x V))=A.length at hAl
  simpa only [List.length_append,List.length_erase_of_mem ha,hQ4,hm,hW12,←hAl] using hh

def GoodPicks (rows : List (List Nat)) (picked : List (List Nat × Nat)) : Prop :=
  (picked.map Prod.fst).Nodup ∧ ∀ p∈picked,p.1∈rows ∧ p.2∈p.1

theorem realize_picks {H K : Hypergraph} (hH : H.Valid) {V : List (List Nat)} {a : Nat}
    (picked : List (List Nat × Nat)) (h : GoodPicks ((H.star a).map (traceRow K V)) picked) :
    ∃ (C : List (List Nat)) (S : List Nat), C.map (traceRow K V)=picked.map Prod.fst ∧
      S.map (fun x=>physicalTripleMask x V)=picked.map Prod.snd ∧ C.Nodup ∧ C⊆H.star a ∧
        S⊆H.vertices ∧ (∀ e∈C,∃ x∈S,x∈e) := by
  induction picked with
  | nil => exact ⟨[],[],rfl,rfl,by simp,by simp,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨hN,hS⟩ := h
    have hn := List.nodup_cons.mp hN
    obtain ⟨hp,hb⟩ := hS p List.mem_cons_self
    obtain ⟨e,he,hE⟩ := List.mem_map.mp hp
    have hb' := hE.symm ▸ hb
    obtain ⟨x,hx,hX⟩ := List.mem_map.mp hb'
    obtain ⟨C,S,hC,hV',hcN,hCA,hs,hHit⟩ := ih ⟨hn.2,fun q hq=>hS q (List.mem_cons_of_mem _ hq)⟩
    have hEC : e∉C := by
      intro h'
      exact hn.1 (hC ▸ hE ▸ List.mem_map_of_mem h')
    have hxE := (List.mem_filter.mp hx).1
    have hxH := (hH.2.2.1 e ((qrStar).mp he).1).2.2 hxE
    refine ⟨e::C,x::S,by simp [hE,hC],by simp [hX,hV'],List.nodup_cons.mpr ⟨hEC,hcN⟩,
      List.cons_subset.mpr ⟨he,hCA⟩,List.cons_subset.mpr ⟨hxH,hs⟩,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hg
    · exact ⟨x,List.mem_cons_self,hxE⟩
    · obtain ⟨y,hy,hyf⟩ := hHit f hg
      exact ⟨y,List.mem_cons_of_mem _ hy,hyf⟩

theorem physical_rainbow_limits {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {a : Nat} (ha : a∈Q) {V : List (List Nat)} (hV : V.Perm (clear H Q).edges)
    {canon : List Nat} (hCanon : (physicalMaskList (clear H Q) V).Perm canon)
    {p : List (List Nat × Nat)} (hp : GoodPicks ((H.star a).map (traceRow (clear H Q) V)) p) :
    (p.length=3 → bitsCovered (p.map Prod.snd)≤6 ∧ ∀ t∈canon,bitsCovered (p.map Prod.snd++[t])≤8) ∧
    (p.length=4 → bitsCovered (p.map Prod.snd)≤7 ∧ ∀ t∈canon,bitsCovered (p.map Prod.snd++[t])≤9) := by
  let K := clear H Q
  obtain ⟨C,S,hC,hs,hN,hCA,hsH,hHit⟩ := realize_picks hH p hp
  have hcLen : C.length=p.length := by simpa only [List.length_map] using congrArg List.length hC
  have hsLen : S.length=p.length := by simpa only [List.length_map] using congrArg List.length hs
  have hBare := anchor_cover_bound hH ht hm hQ hQ4 ha hV hN hCA S hsH hHit
  rw [hcLen,hsLen,hs] at hBare
  have hExtra (t : Nat) (hT : t∈canon) :
      9≤(p.length+1+3)+((26-(p.length+12+bitsCovered (p.map Prod.snd++[t]))+1)/2) := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (hCanon.symm.subset hT)
    have hwH : w∈H.vertices := clear_vertices_subset H Q (mem_triples7.mp hw).1
    have hs' : S++[w]⊆H.vertices := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact hsH h
      · simpa only [List.mem_singleton.mp h] using hwH
    have hHit' : ∀ e∈C, ∃ x∈S++[w],x∈e := by
      intro e he
      obtain ⟨x,hx,hxe⟩ := hHit e he
      exact ⟨x,List.mem_append.mpr (Or.inl hx),hxe⟩
    have h := anchor_cover_bound hH ht hm hQ hQ4 ha hV hN hCA (S++[w]) hs' hHit'
    simpa only [List.length_append,List.length_cons,List.length_nil,List.map_append,List.map_cons,List.map_nil,
      hcLen,hsLen,hs] using h
  constructor <;> intro hh <;> constructor
  · omega
  · intro t ht
    have hb := hExtra t ht
    omega
  · omega
  · intro t ht
    have hb := hExtra t ht
    omega
#print axioms physical_rainbow_limits
end ShanRankNineArithmetic.B51Geometry.FourSix
