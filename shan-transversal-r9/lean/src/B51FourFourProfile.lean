import B51FourSixProfile
set_option autoImplicit false
macro "qFour% " x:ident : term =>
  pure (Lean.mkIdent ((Lean.Name.num (`_private.B51Four5444PinIntegrated) 0).append x.getId.eraseMacroScopes))
local notation "flatMap_nodup_of_disjoint" => qFour% ShanRankNineArithmetic.flatMap_nodup_of_disjoint
local notation "at_most_one_common" => qFour% ShanRankNineArithmetic.at_most_one_common
local notation "sum_map_const" => qFour% ShanRankNineArithmetic.sum_map_const
local notation "sum_map_le" => qFour% ShanRankNineArithmetic.sum_map_le
local notation "quad_common_count" => qFour% ShanRankNineArithmetic.quad_common_count
local notation "transpose" => qFour% ShanRankNineArithmetic.transpose
local notation "perm_nat_sum" => qFour% ShanRankNineArithmetic.perm_nat_sum
local notation "mul_indicator_sum" => qFour% ShanRankNineArithmetic.mul_indicator_sum
local notation "sum_map_add" => qFour% ShanRankNineArithmetic.sum_map_add
local notation "count_eq_for_nodup" => qFour% ShanRankNineArithmetic.count_eq_for_nodup
local notation "star_len" => qFour% ShanRankNineArithmetic.LoFaroGeometry.star_len
local notation "star_iff" => qFour% ShanRankNineArithmetic.LoFaroGeometry.star_iff
local notation "indicator_sum" => qFour% ShanRankNineArithmetic.indicator_sum
local notation "sum_map_mul_left" => qFour% ShanRankNineArithmetic.sum_map_mul_left
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49
def localFourTy (K : Hypergraph) (x : Nat) : Prop :=
  let d := fun j=>countLoad K (K.star x) j
  (d 1=2 ∧ d 2=0 ∧ d 3=0 ∧ d 4=1) ∨
  (d 1=1 ∧ d 2=1 ∧ d 3=1 ∧ d 4=0) ∨
  (d 1=0 ∧ d 2=3 ∧ d 3=0 ∧ d 4=0)

private theorem four_num : ∀ a b c : Fin 5, 1≤a.val → 1≤b.val → 1≤c.val → a.val+(b.val+c.val)=6 →
      (a.val=4 ∧ b.val=1 ∧ c.val=1) ∨ (a.val=1 ∧ b.val=4 ∧ c.val=1) ∨
      (a.val=1 ∧ b.val=1 ∧ c.val=4) ∨ (a.val=2 ∧ b.val=2 ∧ c.val=2) ∨
      (a.val=1 ∧ b.val=2 ∧ c.val=3) ∨ (a.val=1 ∧ b.val=3 ∧ c.val=2) ∨
      (a.val=2 ∧ b.val=1 ∧ c.val=3) ∨ (a.val=2 ∧ b.val=3 ∧ c.val=1) ∨
      (a.val=3 ∧ b.val=1 ∧ c.val=2) ∨ (a.val=3 ∧ b.val=2 ∧ c.val=1) := by decide +kernel

private theorem local_four {K : Hypergraph} (hK : K.Valid) (h4 : (triples7 K).length=4)
    (hMeet : ∀ x∈triples7 K, ∀ y∈triples7 K, ∃ e∈K.edges, x∈e ∧ y∈e)
    {x : Nat} (hx : x∈triples7 K) : localFourTy K x := by
  have hS := star_load hK hMeet hx
  have hL := (star_len K x).trans (mem_triples7.mp hx).2
  have hMin (e : List Nat) (he : e∈K.star x) : 1≤load K e :=
    List.length_pos_of_mem (mem_triplesOn.mpr ⟨hx,((star_iff).mp he).2⟩)
  unfold localFourTy
  generalize h : K.star x = es at hL hS hMin ⊢
  obtain ⟨a,as,rfl⟩ := List.exists_cons_of_length_pos (l:=es) (by omega)
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_length_pos (l:=as) (by simp at hL; omega)
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_length_pos (l:=bs) (by simp at hL; omega)
  have hc : cs=[] := List.eq_nil_of_length_eq_zero (by change cs.length+1+1+1=3 at hL; omega)
  subst cs
  have ha := hMin a (by simp)
  have hb := hMin b (by simp)
  have hc := hMin c (by simp)
  change (load K a+(load K b+(load K c+0)))=(triples7 K).length+2 at hS
  have fa : load K a < 5 := by omega
  have fb : load K b < 5 := by omega
  have fc : load K c < 5 := by omega
  have ht := four_num ⟨_,fa⟩ ⟨_,fb⟩ ⟨_,fc⟩ ha hb hc (show load K a+(load K b+load K c)=6 by omega)
  dsimp only at ht
  rcases ht with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ |
      ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨p,q,r⟩ <;> simp [countLoad,p,q,r]

def fourShape (K : Hypergraph) : Prop :=
  let d := countLoad K K.edges
  (d 0=1 ∧ d 1=8 ∧ d 2=0 ∧ d 3=0 ∧ d 4=1) ∨
  (d 0=3 ∧ d 1=3 ∧ d 2=3 ∧ d 3=1 ∧ d 4=0) ∨
  (d 0=4 ∧ d 1=0 ∧ d 2=6 ∧ d 3=0 ∧ d 4=0)

theorem physical_four_profiles {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9) (hm : H.m=26)
    {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    (h4 : degreeCountOn (clear H Q) (clear H Q).vertices 3=4) :
    let K := clear H Q
    fourShape K ∧ ∀ x∈triples7 K, localFourTy K x := by
  let K := clear H Q
  have h4' : (triples7 K).length=4 := by
    simpa only [K,triples7,degreeCountOn,List.countP_eq_length_filter] using h4
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hMeet := fun x (hx : x∈triples7 K) y (hy : y∈triples7 K) =>
    residual_10_triples_intersect hH ht hm hQ hQ4 hx hy
  have hl (x : Nat) (hx : x∈triples7 K) := local_four hK h4' hMeet hx
  let T := triples7 K
  let f (j x : Nat) := countLoad K (K.star x) j
  have hD (j : Nat) : (T.map (f j)).sum=countLoad K K.edges j*j := incidence_double_count K j
  have h1 : ∀ x∈T, f 1 x=f 3 x+2*f 4 x := by
    intro x hx
    have hh := hl x hx
    change (f 1 x=2 ∧ f 2 x=0 ∧ f 3 x=0 ∧ f 4 x=1) ∨
        (f 1 x=1 ∧ f 2 x=1 ∧ f 3 x=1 ∧ f 4 x=0) ∨
        (f 1 x=0 ∧ f 2 x=3 ∧ f 3 x=0 ∧ f 4 x=0) at hh
    rcases hh with h|h|h <;> omega
  have h2 : ∀ x∈T, f 2 x+2*f 3 x+3*f 4 x=3 := by
    intro x hx
    have hh := hl x hx
    change (f 1 x=2 ∧ f 2 x=0 ∧ f 3 x=0 ∧ f 4 x=1) ∨
        (f 1 x=1 ∧ f 2 x=1 ∧ f 3 x=1 ∧ f 4 x=0) ∨
        (f 1 x=0 ∧ f 2 x=3 ∧ f 3 x=0 ∧ f 4 x=0) at hh
    rcases hh with h|h|h <;> omega
  have h3 : ∀ x∈T, f 3 x+f 4 x ≤1 := by
    intro x hx
    have hh := hl x hx
    change (f 1 x=2 ∧ f 2 x=0 ∧ f 3 x=0 ∧ f 4 x=1) ∨
        (f 1 x=1 ∧ f 2 x=1 ∧ f 3 x=1 ∧ f 4 x=0) ∨
        (f 1 x=0 ∧ f 2 x=3 ∧ f 3 x=0 ∧ f 4 x=0) at hh
    rcases hh with h|h|h <;> omega
  have hA := congrArg List.sum (List.map_congr_left h1)
  have hB := congrArg List.sum (List.map_congr_left h2)
  have hC := sum_map_le T (fun x=>f 3 x+f 4 x) (fun _=>1) h3
  simp only [sum_map_add,sum_map_mul_left,sum_map_const,hD] at hA hB hC
  have hE (L : List (List Nat)) (hm : ∀ e∈L,load K e≤4) :
      countLoad K L 0+countLoad K L 1+countLoad K L 2+countLoad K L 3+countLoad K L 4=L.length := by
    induction L with
    | nil => simp [countLoad]
    | cons e es ih =>
      have hh := ih (fun f hf=>hm f (List.mem_cons_of_mem _ hf))
      have hlim := hm e List.mem_cons_self
      have hval : load K e=0 ∨ load K e=1 ∨ load K e=2 ∨ load K e=3 ∨ load K e=4 := by omega
      rcases hval with p|p|p|p|p <;> simp_all [countLoad] <;> omega
  have hMax (e : List Nat) (_ : e∈K.edges) : load K e≤4 := by
    have h := (List.filter_sublist : (triplesOn K e).Sublist (triples7 K)).length_le
    change (triplesOn K e).length≤4
    simpa only [triplesOn,h4'] using h
  have hE' := hE K.edges hMax
  have hm10 : K.edges.length=10 := hmK
  change T.length=4 at h4'
  refine ⟨?_,hl⟩
  change fourShape K
  unfold fourShape
  dsimp only
  have hc : (countLoad K K.edges 4=1 ∧ countLoad K K.edges 3=0) ∨
      (countLoad K K.edges 4=0 ∧ countLoad K K.edges 3=1) ∨
      (countLoad K K.edges 4=0 ∧ countLoad K K.edges 3=0) := by omega
  rcases hc with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · left; exact ⟨by omega,by omega,by omega,q,p⟩
  · right; left; exact ⟨by omega,by omega,by omega,q,p⟩
  · right; right; exact ⟨by omega,by omega,by omega,q,p⟩
#print axioms physical_four_profiles
end ShanRankNineArithmetic.B51Geometry.FourSix
