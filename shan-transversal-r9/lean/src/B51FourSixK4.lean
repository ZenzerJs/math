import B51FourSixProfile
set_option autoImplicit false
macro "qSixK4% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "flatMap_nodup_of_disjoint" => qSixK4% ShanRankNineArithmetic.flatMap_nodup_of_disjoint
local notation "at_most_one_common" => qSixK4% ShanRankNineArithmetic.at_most_one_common
local notation "sum_map_const" => qSixK4% ShanRankNineArithmetic.sum_map_const
local notation "sum_map_le" => qSixK4% ShanRankNineArithmetic.sum_map_le
local notation "quad_common_count" => qSixK4% ShanRankNineArithmetic.quad_common_count
local notation "transpose" => qSixK4% ShanRankNineArithmetic.transpose
local notation "perm_nat_sum" => qSixK4% ShanRankNineArithmetic.perm_nat_sum
local notation "mul_indicator_sum" => qSixK4% ShanRankNineArithmetic.mul_indicator_sum
local notation "sum_map_add" => qSixK4% ShanRankNineArithmetic.sum_map_add
local notation "count_eq_for_nodup" => qSixK4% ShanRankNineArithmetic.count_eq_for_nodup
local notation "star_len" => qSixK4% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "star_iff" => qSixK4% ShanRankNineArithmetic.LoFaroGeometry.star_iff
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49
def rich (K : Hypergraph) := K.edges.filter (fun e=>decide (load K e=3))
def richStar (K : Hypergraph) (x : Nat) := (K.star x).filter (fun e=>decide (load K e=3))
theorem mem_rich {K : Hypergraph} {e : List Nat} : e∈rich K ↔ e∈K.edges ∧ load K e=3 := by simp [rich]
theorem mem_richStar {K : Hypergraph} {x : Nat} {e : List Nat} :
    e∈richStar K x ↔ e∈rich K ∧ x∈e := by
  rw [richStar,List.mem_filter,mem_rich,(star_iff)]
  simp only [decide_eq_true_eq]
  grind
theorem richStar_two {K : Hypergraph} {x : Nat} (h : countLoad K (K.star x) 3=2) :
    (richStar K x).length=2 := by simpa only [richStar,countLoad,List.countP_eq_length_filter] using h
theorem rich_four {K : Hypergraph} (h : countLoad K K.edges 3=4) : (rich K).length=4 := by
  simpa only [rich,countLoad,List.countP_eq_length_filter] using h

/-- The rich four lines form a complete graph on its six physical triple points:
    every rich pair has a unique triple point at its intersection. -/
theorem rich_pair {K : Hypergraph} (hK : K.Valid)
    (h4 : (rich K).length=4)
    (hl : ∀ x∈triples7 K, (richStar K x).length=2)
    {e f : List Nat} (he : e∈rich K) (hf : f∈rich K) (hne : e≠f) :
    ∃ x∈triples7 K, x∈e ∧ x∈f ∧ ∀ y∈e, y∈f → y=x := by
  let A := (triplesOn K e).flatMap (fun x=>(richStar K x).erase e)
  have hrN (x : Nat) : (richStar K x).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup hK.2.1)
  have hN : A.Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup (List.filter_sublist.nodup hK.1))
    · exact fun x _=>(hrN x).erase _
    · intro x hx y hy hxy g hg hg'
      have px := mem_richStar.mp (List.mem_of_mem_erase hg)
      have py := mem_richStar.mp (List.mem_of_mem_erase hg')
      have hne' := ((hrN x).mem_erase_iff.mp hg).1
      exact hxy (at_most_one_common hK (mem_rich.mp he).1 (mem_rich.mp px.1).1 (Ne.symm hne')
        (mem_triplesOn.mp hx).2 (mem_triplesOn.mp hy).2 px.2 py.2)
  have hL : A.length=3 := by
    rw [List.length_flatMap]
    have hh : ∀ x∈triplesOn K e, ((richStar K x).erase e).length=1 := by
      intro x hx
      obtain ⟨hxT,hxe⟩ := mem_triplesOn.mp hx
      rw [List.length_erase_of_mem (mem_richStar.mpr ⟨he,hxe⟩),hl x hxT]
    have hlen : (triplesOn K e).length=3 := (mem_rich.mp he).2
    rw [List.map_congr_left hh,sum_map_const,hlen]
  have hEA : e∉A := by
    intro hh
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hh
    exact (hrN x).not_mem_erase hx
  have hSub : e::A ⊆ rich K := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact he
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hg
    exact (mem_richStar.mp (List.mem_of_mem_erase h)).1
  have hFA : f∈A := by
    apply Classical.byContradiction
    intro hn
    have hn' : f∉e::A := by simp [Ne.symm hne,hn]
    have hNd : (f::e::A).Nodup := List.nodup_cons.mpr ⟨hn',List.nodup_cons.mpr ⟨hEA,hN⟩⟩
    have hb := hNd.length_le_of_subset (l₂:=rich K) (List.cons_subset.mpr ⟨hf,hSub⟩)
    rw [List.length_cons,List.length_cons,hL,h4] at hb
    omega
  obtain ⟨x,hx,hxf⟩ := List.mem_flatMap.mp hFA
  obtain ⟨hxT,hxe⟩ := mem_triplesOn.mp hx
  have hxf' := (mem_richStar.mp (List.mem_of_mem_erase hxf)).2
  exact ⟨x,hxT,hxe,hxf',fun y hye hyf=>at_most_one_common hK (mem_rich.mp he).1
    (mem_rich.mp hf).1 hne hye hxe hyf hxf'⟩

/-- Each doubly rich line pairs the four rich lines: all four rich lines meet it at
    its two physical triple points, with two rich lines incident per point. -/
theorem double_rich_pair {K : Hypergraph} (hK : K.Valid)
    (h4 : (rich K).length=4) (hl : ∀ x∈triples7 K, (richStar K x).length=2)
    {d r : List Nat} (hd : d∈K.edges) (hdL : load K d=2) (hr : r∈rich K) :
    ∃ x∈triples7 K, x∈d ∧ x∈r ∧ ∀ y∈d, y∈r → y=x := by
  let A := (triplesOn K d).flatMap (richStar K)
  have hne (f : List Nat) (hf : f∈rich K) : d≠f := by
    rintro rfl
    have ht := (mem_rich.mp hf).2
    omega
  have hN : A.Nodup := by
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup (List.filter_sublist.nodup hK.1))
    · exact fun _ _=>List.filter_sublist.nodup (List.filter_sublist.nodup hK.2.1)
    · intro x hx y hy hxy f hxf hyf
      obtain ⟨fh,hx'⟩ := mem_richStar.mp hxf
      exact hxy (at_most_one_common hK hd (mem_rich.mp fh).1 (hne _ fh)
        (mem_triplesOn.mp hx).2 (mem_triplesOn.mp hy).2 hx' (mem_richStar.mp hyf).2)
  have hL : A.length=4 := by
    rw [List.length_flatMap]
    have h : ∀ x∈triplesOn K d, (richStar K x).length=2 := fun x hx=>hl x (mem_triplesOn.mp hx).1
    change (triplesOn K d).length=2 at hdL
    rw [List.map_congr_left h,sum_map_const,hdL]
  have hSub : A ⊆ rich K := by
    intro f hf
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hf
    exact (mem_richStar.mp hm).1
  have hrA : r∈A := by
    apply Classical.byContradiction
    intro hn
    have hb := (List.nodup_cons.mpr ⟨hn,hN⟩).length_le_of_subset
      (l₂:=rich K) (List.cons_subset.mpr ⟨hr,hSub⟩)
    rw [List.length_cons,hL,h4] at hb
    omega
  obtain ⟨x,hx,hxr⟩ := List.mem_flatMap.mp hrA
  obtain ⟨hxT,hxd⟩ := mem_triplesOn.mp hx
  have hxr' := (mem_richStar.mp hxr).2
  exact ⟨x,hxT,hxd,hxr',fun y hyd hyr=>at_most_one_common hK hd (mem_rich.mp hr).1 (hne _ hr) hyd hxd hyr hxr'⟩

theorem physical_six_K4 {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h6 : degreeCountOn (clear H Q) (clear H Q).vertices 3=6) :
    let K := clear H Q
    (rich K).length=4 ∧ (∀ x∈triples7 K, (richStar K x).length=2) ∧
    (∀ r∈rich K, ∀ s∈rich K, r≠s →
      ∃ x∈triples7 K, x∈r ∧ x∈s ∧ ∀ y∈r, y∈s → y=x) ∧
    (∀ d∈K.edges, load K d=2 → ∀ r∈rich K,
      ∃ x∈triples7 K, x∈d ∧ x∈r ∧ ∀ y∈d, y∈r → y=x) := by
  let K := clear H Q
  have hK := clear_valid hH Q
  obtain ⟨hl,_,h3,_,_⟩ := physical_six_profile hH ht hm hQ hQ4 h6
  have hR : (rich K).length=4 := rich_four h3
  have hS := fun x (hx : x∈triples7 K)=>richStar_two (hl x hx).2
  exact ⟨hR,hS,fun _ he _ hf hn=>rich_pair hK hR hS he hf hn,
    fun _ hd hdl _ hr=>double_rich_pair hK hR hS hd hdl hr⟩
#print axioms physical_six_K4
end ShanRankNineArithmetic.B51Geometry.FourSix
