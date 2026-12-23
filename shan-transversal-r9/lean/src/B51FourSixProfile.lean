import B51Four5444PinIntegrated
set_option autoImplicit false
macro "qSix% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "flatMap_nodup_of_disjoint" => qSix% ShanRankNineArithmetic.flatMap_nodup_of_disjoint
local notation "at_most_one_common" => qSix% ShanRankNineArithmetic.at_most_one_common
local notation "sum_map_const" => qSix% ShanRankNineArithmetic.sum_map_const
local notation "sum_map_le" => qSix% ShanRankNineArithmetic.sum_map_le
local notation "quad_common_count" => qSix% ShanRankNineArithmetic.quad_common_count
local notation "transpose" => qSix% ShanRankNineArithmetic.transpose
local notation "perm_nat_sum" => qSix% ShanRankNineArithmetic.perm_nat_sum
local notation "mul_indicator_sum" => qSix% ShanRankNineArithmetic.mul_indicator_sum
local notation "sum_map_add" => qSix% ShanRankNineArithmetic.sum_map_add
local notation "count_eq_for_nodup" => qSix% ShanRankNineArithmetic.count_eq_for_nodup
local notation "star_len" => qSix% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "star_iff" => qSix% ShanRankNineArithmetic.LoFaroGeometry.star_iff
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49
theorem five_triples_not_concurrent {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (hn5 : 5 ≤ (triples7 K).length) {e : List Nat} (he : e∈K.edges) :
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
    apply flatMap_nodup_of_disjoint _ _ (List.filter_sublist.nodup hK.1)
    · exact fun _ _ => (List.filter_sublist.nodup hK.2.1).erase _
    · intro x hx y hy hn f hf hg
      have hfx := List.mem_of_mem_erase hf
      have hfy := List.mem_of_mem_erase hg
      have hN' : f≠e := ((List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).mem_erase_iff.mp hf).1
      exact hn (at_most_one_common hK he ((star_iff).mp hfx).1 (Ne.symm hN')
        (hAll x hx) (hAll y hy) ((star_iff).mp hfx).2 ((star_iff).mp hfy).2)
  have hA : A ⊆ K.edges := by
    intro f hf
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hf
    exact ((star_iff).mp (List.mem_of_mem_erase h)).1
  have hl : A.length=T.length*2 := by
    rw [List.length_flatMap]
    have hg : ∀ x∈T,((K.star x).erase e).length=2 := by
      intro x hx
      rw [List.length_erase_of_mem ((star_iff).mpr ⟨he,hAll x hx⟩),star_len,(mem_triples7.mp hx).2]
    rw [List.map_congr_left hg,sum_map_const]
  have hEA : e ∉ A := by
    intro ha
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ha
    exact (List.filter_sublist.nodup hK.2.1 : (K.star x).Nodup).not_mem_erase hx
  have hc := (List.nodup_cons.mpr ⟨hEA,hN⟩).length_le_of_subset
    (l₂:=K.edges) (List.cons_subset.mpr ⟨he,hA⟩)
  change A.length+1≤K.m at hc
  change 5 ≤ T.length at hn5
  omega
theorem five_triplesOn_le_three {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10)
    (hn5 : 5 ≤ (triples7 K).length)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ f∈K.edges,x∈f ∧ y∈f)
    {e : List Nat} (he : e∈K.edges) : (triplesOn K e).length≤3 := by
  classical
  obtain ⟨x,hx,hxe⟩ := five_triples_not_concurrent hK hmK hn5 he
  let E := triplesOn K e
  have hPick (y : Nat) (hy : y∈E) : ∃ f∈K.star x,y∈f := by
    obtain ⟨f,hf,hxf,hyf⟩ := hMeet x hx y (mem_triplesOn.mp hy).1
    exact ⟨f,(star_iff).mpr ⟨hf,hxf⟩,hyf⟩
  let F (y : Nat) := if hy : y∈E then Classical.choose (hPick y hy) else []
  have hF (y : Nat) (hy : y∈E) : F y∈K.star x ∧ y∈F y := by
    simpa only [F,dite_eq_left hy] using Classical.choose_spec (hPick y hy)
  have hN : (E.map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have hEN : E.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hK.1)
    apply (List.nodup_iff_pairwise_ne.mp hEN).imp_of_mem
    intro y z hy hz hn eq
    have hxy := (star_iff).mp (hF y hy).1
    have hne : e≠F y := fun h=>hxe (h ▸ hxy.2)
    exact hn (at_most_one_common hK he hxy.1 hne (mem_triplesOn.mp hy).2
      (mem_triplesOn.mp hz).2 (hF y hy).2 (eq.symm ▸ (hF z hz).2))
  have hbound := hN.length_le_of_subset (l₂:=K.star x) (fun _ h=>by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (hF y hy).1)
  rw [List.length_map,star_len,(mem_triples7.mp hx).2] at hbound
  exact hbound

/-- Incidences of all degree-three points along the three lines through x:
    x is counted three times, and each other triple point once. -/
theorem star_load {K : Hypergraph} (hK : K.Valid)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ e∈K.edges, x∈e ∧ y∈e)
    {x : Nat} (hx : x∈triples7 K) :
    ((K.star x).map (fun e=>(triplesOn K e).length)).sum = (triples7 K).length+2 := by
  let T := triples7 K
  have hT : T.Nodup := List.filter_sublist.nodup hK.1
  let D := fun y : Nat => (K.star x).countP (fun e=>decide (y∈e))
  have htrans := transpose (K.star x) T (fun e y=>decide (y∈e))
  have heq : ((K.star x).map (fun e=>(triplesOn K e).length)).sum=(T.map D).sum := by
    simpa only [D,T,triplesOn,List.countP_eq_length_filter] using htrans
  rw [heq]
  have hDx : D x=3 := by
    dsimp [D]
    have he : (K.star x).filter (fun e=>decide (x∈e))=K.star x := by
      apply List.filter_eq_self.mpr
      intro e he
      exact decide_eq_true ((star_iff).mp he).2
    rw [List.countP_eq_length_filter,he,star_len,(mem_triples7.mp hx).2]
  have hO : ∀ y∈T.erase x, D y=1 := by
    intro y hy
    exact quad_common_count hK (Ne.symm (hT.mem_erase_iff.mp hy).1)
      (hMeet x hx y (List.mem_of_mem_erase hy))
  have hperm := perm_nat_sum ((List.perm_cons_erase (l:=T) hx).map D)
  rw [List.map_cons,List.sum_cons,hDx,List.map_congr_left hO,sum_map_const,List.length_erase_of_mem hx] at hperm
  change (T.map D).sum=3+(T.length-1)*1 at hperm
  have hp : 0<T.length := List.length_pos_of_mem hx
  change (T.map D).sum=T.length+2
  omega

def load (K : Hypergraph) (e : List Nat) : Nat := (triplesOn K e).length
def countLoad (K : Hypergraph) (es : List (List Nat)) (d : Nat) : Nat :=
  es.countP (fun e=>decide (load K e=d))

/-- Each triple point has exactly one size-two trace line and two size-three trace lines. -/
theorem local_six {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10) (h6 : (triples7 K).length=6)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ e∈K.edges, x∈e ∧ y∈e)
    {x : Nat} (hx : x∈triples7 K) :
    countLoad K (K.star x) 2=1 ∧ countLoad K (K.star x) 3=2 := by
  have hS := star_load hK hMeet hx
  have hL := (star_len K x).trans (mem_triples7.mp hx).2
  have hMax (e : List Nat) (he : e∈K.star x) : load K e ≤3 :=
    five_triplesOn_le_three hK hmK (by omega) hMeet ((star_iff).mp he).1
  generalize h : K.star x = es at hL hS hMax ⊢
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_length_pos (l:=es) (by omega)
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_length_pos (l:=as) (by simpa using (show 0<as.length by simp at hL; omega))
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_length_pos (l:=bs) (by simp at hL; omega)
  have hc : cs=[] := List.eq_nil_of_length_eq_zero (by change cs.length + 1 + 1 + 1 = 3 at hL; omega)
  subst cs
  have ha := hMax a (by simp)
  have hb := hMax b (by simp)
  have hc := hMax c (by simp)
  change (load K a+(load K b+(load K c+0)))=(triples7 K).length+2 at hS
  have ht : (load K a=2 ∧ load K b=3 ∧ load K c=3) ∨
      (load K a=3 ∧ load K b=2 ∧ load K c=3) ∨
      (load K a=3 ∧ load K b=3 ∧ load K c=2) := by omega
  rcases ht with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ <;> simp [countLoad,p,q,r]

theorem incidence_double_count (K : Hypergraph) (d : Nat) :
    ((triples7 K).map (fun x=>countLoad K (K.star x) d)).sum =
    countLoad K K.edges d * d := by
  let E := K.edges.filter (fun e=>decide (load K e=d))
  have hT := transpose (triples7 K) E (fun x e=>decide (x∈e))
  have hrow (x : Nat) : E.countP (fun e=>decide (x∈e))=countLoad K (K.star x) d := by
    simp only [E,Hypergraph.star,countLoad,List.countP_eq_length_filter,List.filter_filter]
    congr 2
    funext e
    simp [Bool.and_comm]
  have hcol (e : List Nat) (he : e∈E) : (triples7 K).countP (fun x=>decide (x∈e))=d := by
    rw [List.countP_eq_length_filter]
    exact decide_eq_true_eq.mp (List.mem_filter.mp he).2
  rw [List.map_congr_left (fun x _=>hrow x),List.map_congr_left hcol,sum_map_const] at hT
  simpa only [countLoad,E,List.countP_eq_length_filter,Nat.mul_comm] using hT

/-- No occurrence of another positive trace size can be hidden in the two census counts. -/
theorem no_other_six {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10) (h6 : (triples7 K).length=6)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ e∈K.edges, x∈e ∧ y∈e)
    {e : List Nat} (he : e∈K.edges) : load K e=0 ∨ load K e=2 ∨ load K e=3 := by
  have hMax := five_triplesOn_le_three hK hmK (by omega) hMeet he
  change load K e ≤3 at hMax
  apply Classical.byContradiction
  intro h
  have h1 : load K e=1 := by omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (l:=triplesOn K e)
    (by intro hh; change (triplesOn K e).length=1 at h1; simp [hh] at h1)
  obtain ⟨hxT,hxe⟩ := mem_triplesOn.mp hx
  have hs := local_six hK hmK h6 hMeet hxT
  have hlen := (star_len K x).trans (mem_triples7.mp hxT).2
  have hp := List.perm_cons_erase ((star_iff).mpr ⟨he,hxe⟩ : e∈K.star x)
  have h2 := hp.countP_eq (p:=fun e=>decide (load K e=2))
  have h3 := hp.countP_eq (p:=fun e=>decide (load K e=3))
  have hdis (L : List (List Nat)) : countLoad K L 2+countLoad K L 3 ≤ L.length := by
    induction L with
    | nil => simp [countLoad]
    | cons f fs ih =>
      by_cases p : load K f=2 <;> by_cases q : load K f=3 <;>
        simp_all [countLoad] <;> omega
  have hh := hdis ((K.star x).erase e)
  simp only [List.length_erase_of_mem ((star_iff).mpr ⟨he,hxe⟩),hlen] at hh
  unfold countLoad at *
  simp [h1] at h2 h3
  omega

/-- Physical six-triple support census; in particular no ad hoc labelling or search premise. -/
theorem physical_six_profile {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h6 : degreeCountOn (clear H Q) (clear H Q).vertices 3=6) :
    let K := clear H Q
    (∀ x∈triples7 K, countLoad K (K.star x) 2=1 ∧ countLoad K (K.star x) 3=2) ∧
    countLoad K K.edges 2=3 ∧ countLoad K K.edges 3=4 ∧
    (∀ e∈K.edges, load K e=0 ∨ load K e=2 ∨ load K e=3) ∧ countLoad K K.edges 0=3 := by
  let K := clear H Q
  have h6' : (triples7 K).length=6 := by
    simpa only [K,triples7,degreeCountOn,List.countP_eq_length_filter] using h6
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hMeet := fun x (hx : x∈triples7 K) y (hy : y∈triples7 K) =>
    residual_10_triples_intersect hH ht hm hQ hQ4 hx hy
  have hl := fun x (hx : x∈triples7 K) => local_six hK hmK h6' hMeet hx
  have h2 := incidence_double_count K 2
  have h3 := incidence_double_count K 3
  rw [List.map_congr_left (fun x hx=>(hl x hx).1),sum_map_const,h6'] at h2
  rw [List.map_congr_left (fun x hx=>(hl x hx).2),sum_map_const,h6'] at h3
  have hOnly := fun e (he : e∈K.edges) => no_other_six hK hmK h6' hMeet he
  have hC : ∀ L : List (List Nat), (∀ e∈L, load K e=0 ∨ load K e=2 ∨ load K e=3) →
      countLoad K L 0+countLoad K L 2+countLoad K L 3=L.length := by
    intro L
    induction L with
    | nil => simp [countLoad]
    | cons e es ih =>
      intro h
      have i := ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
      rcases h e List.mem_cons_self with p|p|p <;> simp_all [countLoad]
        <;> omega
  have ht' := hC K.edges hOnly
  have hm10 : K.edges.length=10 := hmK
  have hc2 : countLoad K K.edges 2=3 := by omega
  have hc3 : countLoad K K.edges 3=4 := by omega
  have hc0 : countLoad K K.edges 0=3 := by omega
  exact ⟨hl,hc2,hc3,hOnly,hc0⟩
#print axioms physical_six_profile
end ShanRankNineArithmetic.B51Geometry.FourSix
