import FourQuadT3ThreeComplete
import FourQuadTinyAtMostOne
import FourQuadTwoUnified
import FourQuadSevenUnified
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourResidual
open B50Common LoFaroGeometry RainbowB49 B51Zero
local notation "FC_flatMap_nodup_of_disjoint" => b51Priv% ShanRankNineArithmetic.flatMap_nodup_of_disjoint
local notation "FC_star_len" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "FC_star_iff" => b51Priv% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "FC_sum_map_const" => b51Priv% ShanRankNineArithmetic.sum_map_const
local notation "FC_sum_map_le" => b51Priv% ShanRankNineArithmetic.sum_map_le
local notation "FC_at_most_one_common" => b51Priv% ShanRankNineArithmetic.at_most_one_common
theorem many_triples_not_concurrent {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (h7 : 7≤(triples7 K).length) {e : List Nat} (he : e∈K.edges) :
    ∃ x∈triples7 K, x∉e := by
  classical
  apply Classical.byContradiction
  intro hh
  let T := triples7 K
  let A := T.flatMap (fun x => (K.star x).erase e)
  have hAll (x : Nat) (hx : x∈T) : x∈e := by
    apply Classical.byContradiction
    exact fun h => hh ⟨x,hx,h⟩
  have hN : A.Nodup := by
    apply (FC_flatMap_nodup_of_disjoint) _ _ (List.filter_sublist.nodup hK.1)
    · exact fun _ _ => (List.filter_sublist.nodup hK.2.1).erase _
    · intro x hx y hy hn f hf hg
      have hfx := List.mem_of_mem_erase hf
      have hfy := List.mem_of_mem_erase hg
      have hN' : f≠e := ((List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).mem_erase_iff.mp hf).1
      exact hn ((FC_at_most_one_common) hK he ((FC_star_iff).mp hfx).1 (Ne.symm hN')
        (hAll x hx) (hAll y hy) ((FC_star_iff).mp hfx).2 ((FC_star_iff).mp hfy).2)
  have hA : A ⊆ K.edges := by
    intro f hf
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hf
    exact ((FC_star_iff).mp (List.mem_of_mem_erase h)).1
  have hl : A.length=(triples7 K).length*2 := by
    rw [List.length_flatMap]
    have hg : ∀ x∈T,((K.star x).erase e).length=2 := by
      intro x hx
      rw [List.length_erase_of_mem ((FC_star_iff).mpr ⟨he,hAll x hx⟩),(FC_star_len),(mem_triples7.mp hx).2]
    rw [List.map_congr_left hg,(FC_sum_map_const)]
  have hc := hN.length_le_of_subset hA
  change A.length≤K.m at hc
  omega
theorem occurrences_at_most_three {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (h7 : 7≤(triples7 K).length)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {e : List Nat} (he : e∈K.edges) : (triplesOn K e).length≤3 := by
  classical
  obtain ⟨x,hx,hxe⟩ := many_triples_not_concurrent hK hmK h7 he
  let E := triplesOn K e
  have hPick (y : Nat) (hy : y∈E) : ∃ f∈K.star x,y∈f := by
    obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hx y (mem_triplesOn.mp hy).1
    exact ⟨f,(FC_star_iff).mpr ⟨hf,hxf⟩,hyf⟩
  let F (y : Nat) := if hy : y∈E then Classical.choose (hPick y hy) else []
  have hF (y : Nat) (hy : y∈E) : F y∈K.star x ∧ y∈F y := by
    simpa only [F,dite_eq_left hy] using Classical.choose_spec (hPick y hy)
  have hN : (E.map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hEN : E.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hK.1)
    apply (List.nodup_iff_pairwise_ne.mp hEN).imp_of_mem
    intro y z hy hz hn eq
    have hxy := (FC_star_iff).mp (hF y hy).1
    have hne : e≠F y := fun h=>hxe (h ▸ hxy.2)
    exact hn ((FC_at_most_one_common) hK he hxy.1 hne (mem_triplesOn.mp hy).2
      (mem_triplesOn.mp hz).2 (hF y hy).2 (eq.symm ▸ (hF z hz).2))
  have hbound := hN.length_le_of_subset (l₂:=K.star x) (fun _ h=>by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (hF y hy).1)
  rw [List.length_map,(FC_star_len),(mem_triples7.mp hx).2] at hbound
  exact hbound
theorem meet_bound {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f) : (triples7 K).length≤7 := by
  classical
  by_cases h7 : 7≤(triples7 K).length
  · have hn : triples7 K ≠ [] := by intro he; rw [he] at h7; contradiction
    obtain ⟨x,hxT⟩ := List.exists_mem_of_ne_nil _ hn
    let F := fun f => (triplesOn K f).erase x
    let L := (K.star x).flatMap F
    have hS : triples7 K ⊆ x::L := by
      intro y hy
      by_cases h : y=x
      · simp [h]
      · obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hxT y hy
        have hm : y∈F f := (List.mem_erase_of_ne h).mpr (mem_triplesOn.mpr ⟨hy,hyf⟩)
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,(FC_star_iff).mpr ⟨hf,hxf⟩,hm⟩)
    have hN : (triples7 K).Nodup := List.filter_sublist.nodup hK.1
    have hs := hN.length_le_of_subset hS
    have hsL : L.length≤6 := by
      rw [List.length_flatMap]
      have hh := (FC_sum_map_le) (K.star x) (fun f=>(F f).length) (fun _=>2) (fun f hf=>by
        obtain ⟨hfk,hfx⟩ := (FC_star_iff).mp hf
        have hle := occurrences_at_most_three hK hmK h7 hMeet hfk
        dsimp [F]
        rw [List.length_erase_of_mem (mem_triplesOn.mpr ⟨hxT,hfx⟩)]
        omega)
      rw [(FC_sum_map_const),(FC_star_len),(mem_triples7.mp hxT).2] at hh
      exact hh
    rw [List.length_cons] at hs
    omega
  · omega
theorem residual_456 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    let t:=degreeCountOn (clear H Q) (clear H Q).vertices 3
    t=4 ∨ t=5 ∨ t=6 := by
  let K:=clear H Q
  let t:=degreeCountOn K K.vertices 3
  change t=4 ∨ t=5 ∨ t=6
  obtain ⟨hK,hmK,_⟩:=residual_10_degree_le_three hH ht hm hQ hQ4
  have hCap:=meet_bound hK hmK (fun _ hx _ hy=>residual_10_triples_intersect hH ht hm hQ hQ4 hx hy)
  have hh:t≤7 := by simpa only [t,degreeCountOn,List.countP_eq_length_filter,triples7] using hCap
  have h1 : ¬t≤1 := fun h=> Four4444.low_at_most_one_excluded hH ht hm hd hQ hQ4 h
  have h2 : t≠2 := fun h=>actual_two_unified hH ht hm hd hQ hQ4 h
  have h3 : t≠3 := fun h=>Four4444.exclude_four_quad_t3_three_checked hH ht hm hd hQ hQ4 h
  have h7 : t≠7 := original_four_seven_replayed hH ht hm hd hQ hQ4
  omega
#print axioms meet_bound
#print axioms residual_456
end ShanRankNineArithmetic.B51Geometry.FourResidual
