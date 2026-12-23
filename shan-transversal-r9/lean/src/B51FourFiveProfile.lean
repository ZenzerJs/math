import B51FourSixK4
set_option autoImplicit false
macro "qFive% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "flatMap_nodup_of_disjoint" => qFive% ShanRankNineArithmetic.flatMap_nodup_of_disjoint
local notation "at_most_one_common" => qFive% ShanRankNineArithmetic.at_most_one_common
local notation "sum_map_const" => qFive% ShanRankNineArithmetic.sum_map_const
local notation "sum_map_le" => qFive% ShanRankNineArithmetic.sum_map_le
local notation "quad_common_count" => qFive% ShanRankNineArithmetic.quad_common_count
local notation "transpose" => qFive% ShanRankNineArithmetic.transpose
local notation "perm_nat_sum" => qFive% ShanRankNineArithmetic.perm_nat_sum
local notation "mul_indicator_sum" => qFive% ShanRankNineArithmetic.mul_indicator_sum
local notation "sum_map_add" => qFive% ShanRankNineArithmetic.sum_map_add
local notation "count_eq_for_nodup" => qFive% ShanRankNineArithmetic.count_eq_for_nodup
local notation "star_len" => qFive% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "star_iff" => qFive% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "indicator_sum" => qFive% ShanRankNineArithmetic.indicator_sum
local notation "sum_map_mul_left" => qFive% ShanRankNineArithmetic.sum_map_mul_left
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49
private theorem pair_cap {K : Hypergraph} (hK : K.Valid) (T : List Nat) (hT : T.Nodup)
    {e f : List Nat} (he : e∈K.edges) (hf : f∈K.edges) (hne : e≠f) :
    T.countP (fun x=>decide (x∈e ∧ x∈f)) ≤1 := by
  let A := T.filter (fun x=>decide (x∈e ∧ x∈f))
  change _ ≤1
  rw [List.countP_eq_length_filter]
  change A.length≤1
  by_cases h : A=[]
  · simp [h]
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (l:=A) h
    have hi : A⊆[x] := by
      intro y hy
      obtain ⟨hxe,hxf⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
      obtain ⟨hye,hyf⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
      have hh := at_most_one_common hK he hf hne hye hxe hyf hxf
      simp [hh]
    exact (List.filter_sublist.nodup hT).length_le_of_subset hi

private theorem rich_three_forces_six {K : Hypergraph} (hK : K.Valid) {e f g : List Nat}
    (he : e∈rich K) (hf : f∈rich K) (hg : g∈rich K) (hef : e≠f) (heg : e≠g) (hfg : f≠g) :
    6≤(triples7 K).length := by
  let T := triples7 K
  have hT : T.Nodup := List.filter_sublist.nodup hK.1
  have hab := pair_cap hK T hT (mem_rich.mp he).1 (mem_rich.mp hf).1 hef
  have hac := pair_cap hK T hT (mem_rich.mp he).1 (mem_rich.mp hg).1 heg
  have hbc := pair_cap hK T hT (mem_rich.mp hf).1 (mem_rich.mp hg).1 hfg
  let I (e : List Nat) (x : Nat) := if x∈e then 1 else 0
  let J (e f : List Nat) (x : Nat) := if x∈e ∧ x∈f then 1 else 0
  have hI (r : List Nat) (hr : r∈rich K) : (T.map (I r)).sum=3 := by
    have hp := indicator_sum T (fun x=>decide (x∈r))
    have hh := (mem_rich.mp hr).2
    have hlen : T.countP (fun x=>decide (x∈r))=3 := by
      rw [List.countP_eq_length_filter]; exact hh
    simpa only [I,decide_eq_true_eq] using hp.trans hlen
  have hJ (r s : List Nat) : (T.map (J r s)).sum=T.countP (fun x=>decide (x∈r ∧ x∈s)) := by
    simpa only [J,decide_eq_true_eq] using indicator_sum T (fun x=>decide (x∈r ∧ x∈s))
  have hP := sum_map_le T (fun x=>I e x+I f x+I g x)
    (fun x=>1+J e f x+J e g x+J f g x) (fun x _=>by
      by_cases p : x∈e <;> by_cases q : x∈f <;> by_cases r : x∈g <;> simp [I,J,p,q,r])
  simp only [sum_map_add,sum_map_const,hI e he,hI f hf,hI g hg,hJ] at hP
  change 6≤T.length
  omega

private theorem rich_le_two_of_five {K : Hypergraph} (hK : K.Valid) (h5 : (triples7 K).length=5) :
    (rich K).length ≤ 2 := by
  have hN : (rich K).Nodup := List.filter_sublist.nodup hK.2.1
  by_cases h : (rich K).length ≤2
  · exact h
  · have hpos : 0<(rich K).length := by omega
    obtain ⟨e,es,hE⟩ := List.exists_cons_of_length_pos hpos
    have hp : 0<es.length := by rw [hE] at h; simp at h; omega
    obtain ⟨f,fs,rfl⟩ := List.exists_cons_of_length_pos hp
    have hp : 0<fs.length := by rw [hE] at h; change ¬ fs.length+1+1 ≤2 at h; omega
    obtain ⟨g,gs,rfl⟩ := List.exists_cons_of_length_pos hp
    have hh := rich_three_forces_six hK (e:=e) (f:=f) (g:=g)
      (by simp [hE]) (by simp [hE]) (by simp [hE])
      (by rw [hE] at hN; simpa only [List.nodup_cons,List.mem_cons,not_or] using (show e≠f from
        fun eq=>(List.nodup_cons.mp hN).1 (by simp [eq])))
      (by rw [hE] at hN; exact fun eq=>(List.nodup_cons.mp hN).1 (by simp [eq]))
      (by rw [hE] at hN; exact fun eq=>(List.nodup_cons.mp (List.nodup_cons.mp hN).2).1 (by simp [eq]))
    omega

theorem local_five {K : Hypergraph} (hK : K.Valid) (hmK : K.m=10) (h5 : (triples7 K).length=5)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ e∈K.edges, x∈e ∧ y∈e)
    {x : Nat} (hx : x∈triples7 K) :
    let es := K.star x
    (countLoad K es 3=1 ∧ countLoad K es 2=2 ∧ countLoad K es 1=0) ∨
    (countLoad K es 3=2 ∧ countLoad K es 2=0 ∧ countLoad K es 1=1) := by
  have hS := star_load hK hMeet hx
  have hL := (star_len K x).trans (mem_triples7.mp hx).2
  have hMax (e : List Nat) (he : e∈K.star x) : load K e ≤3 :=
    five_triplesOn_le_three hK hmK (by omega) hMeet ((star_iff).mp he).1
  generalize h : K.star x = es at hL hS hMax ⊢
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_length_pos (l:=es) (by omega)
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_length_pos (l:=as) (by simp at hL; omega)
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_length_pos (l:=bs) (by simp at hL; omega)
  have hc : cs=[] := List.eq_nil_of_length_eq_zero (by change cs.length+1+1+1=3 at hL; omega)
  subst cs
  have ha := hMax a (by simp)
  have hb := hMax b (by simp)
  have hc := hMax c (by simp)
  change (load K a+(load K b+(load K c+0)))=(triples7 K).length+2 at hS
  have ht : (load K a=1 ∧ load K b=3 ∧ load K c=3) ∨ (load K a=3 ∧ load K b=1 ∧ load K c=3) ∨
      (load K a=3 ∧ load K b=3 ∧ load K c=1) ∨ (load K a=2 ∧ load K b=2 ∧ load K c=3) ∨
      (load K a=2 ∧ load K b=3 ∧ load K c=2) ∨ (load K a=3 ∧ load K b=2 ∧ load K c=2) := by omega
  rcases ht with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ <;> simp [countLoad,p,q,r]

theorem physical_five_profile {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h5 : degreeCountOn (clear H Q) (clear H Q).vertices 3=5) :
    let K := clear H Q
    countLoad K K.edges 3=2 ∧ countLoad K K.edges 2=4 ∧ countLoad K K.edges 1=1 ∧
    (∀ x∈triples7 K, let es := K.star x
      (countLoad K es 3=1 ∧ countLoad K es 2=2 ∧ countLoad K es 1=0) ∨
      (countLoad K es 3=2 ∧ countLoad K es 2=0 ∧ countLoad K es 1=1)) := by
  let K := clear H Q
  have h5' : (triples7 K).length=5 := by
    simpa only [K,triples7,degreeCountOn,List.countP_eq_length_filter] using h5
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hMeet := fun x (hx : x∈triples7 K) y (hy : y∈triples7 K) =>
    residual_10_triples_intersect hH ht hm hQ hQ4 hx hy
  have hl := fun x (hx : x∈triples7 K) => local_five hK hmK h5' hMeet hx
  let T := triples7 K
  let f (d x : Nat) := countLoad K (K.star x) d
  change ∀ x∈T, (f 3 x=1 ∧ f 2 x=2 ∧ f 1 x=0) ∨
    (f 3 x=2 ∧ f 2 x=0 ∧ f 1 x=1) at hl
  have hD (d : Nat) : (T.map (f d)).sum=countLoad K K.edges d*d := incidence_double_count K d
  have hb := rich_le_two_of_five hK h5'
  have hb' : countLoad K K.edges 3≤2 := by
    simpa only [countLoad,rich,List.countP_eq_length_filter] using hb
  have hL := sum_map_le T (fun _=>1) (f 3) (fun x hx=>by
    rcases hl x hx with ⟨p,_,_⟩ | ⟨p,_,_⟩ <;> rw [p] <;> decide)
  have h2 : ∀ x∈T, f 2 x+2*f 3 x=4 := by
    intro x hx
    rcases hl x hx with ⟨p,q,r⟩ | ⟨p,q,r⟩ <;> omega
  have h1 : ∀ x∈T, f 1 x+1=f 3 x := by
    intro x hx
    rcases hl x hx with ⟨p,q,r⟩ | ⟨p,q,r⟩ <;> omega
  have hp := congrArg List.sum (List.map_congr_left h2)
  have hq := congrArg List.sum (List.map_congr_left h1)
  rw [sum_map_const,hD] at hL
  simp only [sum_map_add,sum_map_mul_left,sum_map_const,hD] at hp hq
  change T.length=5 at h5'
  have hr : countLoad K K.edges 3=2 := by omega
  have hd : countLoad K K.edges 2=4 := by omega
  have hu : countLoad K K.edges 1=1 := by omega
  exact ⟨hr,hd,hu,hl⟩
#print axioms physical_five_profile
end ShanRankNineArithmetic.B51Geometry.FourSix
