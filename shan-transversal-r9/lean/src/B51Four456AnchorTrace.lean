import B51Four456ActualModels
import B51FourFewLifts
set_option autoImplicit false
macro "qTrace% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "qtCommon" => qTrace% ShanRankNineArithmetic.commonPoint
local notation "qtLinear" => qTrace% ShanRankNineArithmetic.at_most_one_common
local notation "qtStar" => qTrace% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "qtOuter" => qTrace% ShanRankNineArithmetic.B50Common.star_anchor_outer
local notation "qtOutside" => qTrace% ShanRankNineArithmetic.B50Common.outside_line_info
local notation "qtDegree" => qTrace% ShanRankNineArithmetic.B51Geometry.degree_point_count_identity
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49

def tracePoints (K : Hypergraph) (e : List Nat) := e.filter (fun x=>decide (2≤K.degree x))
def traceRow (K : Hypergraph) (V : List (List Nat)) (e : List Nat) :=
  (tracePoints K e).map (fun x=>physicalTripleMask x V)
def hasBit (row : List Nat) (i : Nat) := row.any (fun m=>m.testBit i)
def bitsCovered (ms : List Nat) := (List.range 10).countP (fun i=>hasBit ms i)

theorem mask_degree {K : Hypergraph} {V : List (List Nat)} (hv : V.Perm K.edges) (h10 : K.m=10) (x : Nat) :
    overlap 10 (physicalTripleMask x V) (physicalTripleMask x V)=K.degree x := by
  have hVL := hv.length_eq.trans h10
  rw [←hVL,overlap_actual,hv.countP_eq]
  simp only [and_self,Hypergraph.degree]

theorem mask_linear {K : Hypergraph} (hk : K.Valid) {V : List (List Nat)} (hv : V.Perm K.edges)
    (h10 : K.m=10) {x y : Nat} (hne : x≠y) :
    overlap 10 (physicalTripleMask x V) (physicalTripleMask y V) ≤1 := by
  rw [←hv.length_eq.trans h10,overlap_actual,hv.countP_eq]
  by_cases h : ∃ e∈K.edges,x∈e ∧ y∈e
  · exact Nat.le_of_eq (triple_pair_count_one hk hne h)
  · have hz : K.edges.countP (fun e=>decide (x∈e ∧ y∈e))=0 :=
      List.countP_eq_zero.mpr (fun e he hh=>h ⟨e,he,decide_eq_true_eq.mp hh⟩)
    omega

theorem mask_inj_large {K : Hypergraph} (hk : K.Valid) {V : List (List Nat)} (hv : V.Perm K.edges)
    (h10 : K.m=10) {x y : Nat} (hx : 2≤K.degree x) (he : physicalTripleMask x V=physicalTripleMask y V) : x=y := by
  by_cases hh : x=y
  · exact hh
  · have h := mask_linear hk hv h10 hh
    rw [←he,mask_degree hv h10] at h
    omega

theorem trace_row_nodup {H K : Hypergraph} (hH : H.Valid) (hK : K.Valid) {e : List Nat}
    (he : e∈H.edges) {V : List (List Nat)} (hv : V.Perm K.edges) (h10 : K.m=10) :
    (traceRow K V e).Nodup := by
  rw [traceRow,List.nodup_iff_pairwise_ne,List.pairwise_map]
  have hn : (tracePoints K e).Nodup := List.filter_sublist.nodup (hH.2.2.1 e he).1
  exact (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem (fun {x _} hx _ hne hEq =>
    hne (mask_inj_large hK hv h10 (decide_eq_true_eq.mp (List.mem_filter.mp hx).2) hEq))

theorem row_block {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {V : List (List Nat)} (hV : V.Perm (clear H Q).edges) {canon : List Nat}
    (hc : (physicalMaskList (clear H Q) V).Perm canon) {e : List Nat} {b : Nat}
    (hb : b∈traceRow (clear H Q) V e) :
    b<1024 ∧ ((overlap 10 b b=2 ∧ ∀ t∈canon,overlap 10 b t≤1) ∨ (b∈canon ∧ overlap 10 b b=3)) := by
  let K := clear H Q
  obtain ⟨hK,hmK,hD⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  have hx2 : 2≤K.degree x := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hx3 : K.degree x≤3 := hD x
  have hd := mask_degree hV hmK x
  have hup := physical_mask_lt x V
  rw [hV.length_eq.trans hmK] at hup
  refine ⟨hup,?_⟩
  by_cases h : K.degree x=2
  · left
    refine ⟨hd.trans h,?_⟩
    intro t ht'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hc.symm.subset ht')
    have dyd : K.degree y=3 := (mem_triples7.mp hy).2
    exact mask_linear hK hV hmK (fun he=>by subst y; omega)
  · right
    have h3 : K.degree x=3 := by omega
    obtain ⟨u,hu,hxu⟩ : ∃ u∈K.edges,x∈u := by
      have hp : 0<K.degree x := by omega
      obtain ⟨u,hu,h'⟩ := List.countP_pos_iff.mp hp
      exact ⟨u,hu,decide_eq_true_eq.mp h'⟩
    have hxT : x∈triples7 K := mem_triples7.mpr ⟨(hK.2.2.1 u hu).2.2 hxu,h3⟩
    exact ⟨hc.subset (List.mem_map.mpr ⟨x,hxT,rfl⟩),hd.trans h3⟩

theorem row_disjoint_bits {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) {V : List (List Nat)} (hv : V.Perm (clear H Q).edges)
    (h10 : (clear H Q).m=10) {b c : Nat} (hb : b∈traceRow (clear H Q) V e)
    (hc : c∈traceRow (clear H Q) V e) (hne : b≠c) : overlap 10 b c=0 := by
  let K := clear H Q
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
  have hxE := (List.mem_filter.mp hx).1
  have hyE := (List.mem_filter.mp hy).1
  have hOutside := (qtOutside).mp (qtOuter ha he)
  rw [←hv.length_eq.trans h10,overlap_actual,hv.countP_eq]
  apply List.countP_eq_zero.mpr
  intro w hw hh
  obtain ⟨hX,hY⟩ := decide_eq_true_eq.mp hh
  have hEW : e≠w := fun h=>hOutside.2 (h ▸ hw)
  have hxy : x=y := qtLinear hH hOutside.1 ((clear_edges_sublist H Q).subset hw) hEW hxE hyE hX hY
  exact hne (hxy ▸ rfl)

theorem different_rows_no_shared_block {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (ha : a∈Q)
    {e f : List Nat} (he : e∈H.star a) (hf : f∈H.star a) (hef : e≠f)
    {V : List (List Nat)} (hv : V.Perm (clear H Q).edges) (h10 : (clear H Q).m=10)
    {b : Nat} (hb : b∈traceRow (clear H Q) V e) : b∉traceRow (clear H Q) V f := by
  let K := clear H Q
  intro hb'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨y,hy,hE⟩ := List.mem_map.mp hb'
  obtain ⟨hxe,hx2'⟩ := List.mem_filter.mp hx
  have hx2 : 2≤K.degree x := decide_eq_true_eq.mp hx2'
  have hxy := mask_inj_large (clear_valid hH Q) hv h10 hx2 hE.symm
  subst y
  have hxf := (List.mem_filter.mp hy).1
  have he' := (qtStar).mp he
  have hf' := (qtStar).mp hf
  have hax := qtLinear hH he'.1 hf'.1 hef he'.2 hxe hf'.2 hxf
  have hp : 0<K.degree x := by omega
  obtain ⟨w,hw,hxw⟩ := List.countP_pos_iff.mp hp
  exact ((mem_clear_edges H Q w).mp hw).2 a ha (hax ▸ decide_eq_true_eq.mp hxw)

theorem trace_lifts {K : Hypergraph} {V : List (List Nat)} (hv : V.Perm K.edges) (h10 : K.m=10) (e : List Nat) :
    (traceRow K V e).countP (fun b=>decide (overlap 10 b b=3))=threeHits K e := by
  rw [traceRow,List.countP_map,tracePoints,List.countP_filter]
  apply List.countP_congr
  intro x _
  simp [mask_degree hv h10]
  omega

theorem absent_single {H : Hypergraph} (hH : H.Valid) {Q : List Nat} {a : Nat} (_ha : a∈Q)
    {e : List Nat} (he : e∈H.star a) {V : List (List Nat)} (hv : V.Perm (clear H Q).edges)
    {i : Nat} (hi : i<V.length) (hMiss : hasBit (traceRow (clear H Q) V e) i=false) :
    singletonContact (clear H Q) e V[i]=true := by
  let K := clear H Q
  have hw := hv.subset (List.getElem_mem hi)
  have he' := (qtStar).mp he
  obtain ⟨x,hxe,hxw⟩ := qtCommon hH he'.1 ((clear_edges_sublist H Q).subset hw)
  have hpos : 0<K.degree x := List.countP_pos_iff.mpr ⟨V[i],hw,decide_eq_true hxw⟩
  have hn : ¬2≤K.degree x := by
    intro h2
    have htrace : physicalTripleMask x V∈traceRow K V e :=
      List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hxe,decide_eq_true h2⟩,rfl⟩
    have hit : (traceRow K V e).any (fun m=>m.testBit i)=true := List.any_eq_true.mpr ⟨_,htrace,(physicalTripleMask_bit_at x V i hi).trans (decide_eq_true hxw)⟩
    change (traceRow K V e).any (fun m=>m.testBit i)=false at hMiss
    exact Bool.noConfusion (hMiss.symm.trans hit)
  exact List.any_eq_true.mpr ⟨x,hxw,decide_eq_true ⟨hxe,by change K.degree x=1;omega⟩⟩

theorem trace_absences {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) {a : Nat} (ha : a∈Q)
    {V : List (List Nat)} (hv : V.Perm (clear H Q).edges) {canon : List Nat}
    (hc : (physicalMaskList (clear H Q) V).Perm canon) {i : Nat} (hi : i<10) :
    ((H.star a).map (traceRow (clear H Q) V)).countP (fun R=> !(hasBit R i))
      ≤canon.countP (fun m=>m.testBit i) := by
  let K := clear H Q
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hiV : i<V.length := (hv.length_eq.trans hmK).symm ▸ hi
  let w := V[i]
  have hw : w∈K.edges := hv.subset (List.getElem_mem hiV)
  have hM : (H.star a).countP (fun e=> !(hasBit (traceRow K V e) i))≤
      (H.star a).countP (fun e=>singletonContact K e w) := by
    apply List.countP_mono_left
    intro e he h
    exact absent_single hH ha he hv hiV (by simpa using h)
  have hCap := singleton_contacts_capped hH ht hm hQ hQ4 ha hw
  rw [singletonLines,← List.countP_eq_length_filter] at hCap
  rw [List.countP_map,←hc.countP_eq,physicalMaskList,List.countP_map]
  have hRight : (triples7 K).countP ((fun m=>m.testBit i) ∘ fun x=>physicalTripleMask x V)=degreeCountOn K w 3 := by
    rw [qtDegree hK hK (fun _ h=>h) 3 (by decide) hw]
    apply List.countP_congr
    intro x _
    change (physicalTripleMask x V).testBit i=true ↔ decide (x∈w)=true
    rw [physicalTripleMask_bit_at x V i hiV]
  calc
    _ ≤ _ := hM
    _ ≤ degreeCountOn K w 3 := hCap
    _ = _ := hRight.symm

#print axioms trace_absences
end ShanRankNineArithmetic.B51Geometry.FourSix
