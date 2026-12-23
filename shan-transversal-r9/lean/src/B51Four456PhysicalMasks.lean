import B51Four456Words
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49

/-- Number of joint 1-bits among the low n positions; endianness is the first label = bit zero. -/
def overlap : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,a,b => (if a%2=1 ∧ b%2=1 then 1 else 0)+overlap n (a/2) (b/2)

theorem overlap_actual (V : List (List Nat)) (x y : Nat) :
    overlap V.length (physicalTripleMask x V) (physicalTripleMask y V)=
    V.countP (fun e=>decide (x∈e ∧ y∈e)) := by
  induction V with
  | nil => rfl
  | cons e V ih =>
    have hstep (z : Nat) : physicalTripleMask z (e::V)/2=physicalTripleMask z V ∧
        physicalTripleMask z (e::V)%2=(if z∈e then 1 else 0) := by
      rw [physicalTripleMask]
      by_cases hz : z∈e <;> simp [hz] <;> omega
    simp only [List.length_cons,overlap,(hstep x).1,(hstep y).1,(hstep x).2,(hstep y).2,
      ih,List.countP_cons,decide_eq_true_eq]
    by_cases hx : x∈e <;> by_cases hy : y∈e <;> simp [hx,hy,Nat.add_comm]

theorem physical_mask_lt (x : Nat) (V : List (List Nat)) : physicalTripleMask x V<2^V.length := by
  induction V with
  | nil => simp [physicalTripleMask]
  | cons e V ih =>
    rw [physicalTripleMask,List.length_cons,Nat.pow_succ]
    by_cases h : x∈e <;> simp [h] <;> omega

def physicalMaskList (K : Hypergraph) (V : List (List Nat)) :=
  (triples7 K).map (fun x=>physicalTripleMask x V)

structure MaskSystem (t : Nat) (word L : List Nat) : Prop where
  pointCount : L.length=t
  distinct : L.Nodup
  triples : ∀ p∈L, p<1024 ∧ overlap 10 p p=3
  pairMeet : ∀ p∈L, ∀ q∈L, p≠q → overlap 10 p q=1
  columns : ∀ i (h : i<word.length), L.countP (fun p=>p.testBit i)=word[i]

theorem physical_456_mask_system {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {t : Nat} (hCount : degreeCountOn (clear H Q) (clear H Q).vertices 3=t)
    (hts : t=4 ∨ t=5 ∨ t=6) :
    let K := clear H Q
    ∃ V : List (List Nat), V.Perm K.edges ∧ V.map (load K)∈canonicalWords t ∧
      MaskSystem t (V.map (load K)) (physicalMaskList K V) := by
  let K := clear H Q
  obtain ⟨V,hV,hWord⟩ := physical_456_ordered_load_words hH ht hm hQ hQ4 hCount hts
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hVL : V.length=10 := hV.length_eq.trans hmK
  let T := triples7 K
  let P := fun x=>physicalTripleMask x V
  have hdiag (x : Nat) (hx : x∈T) : overlap 10 (P x) (P x)=3 := by
    rw [←hVL,overlap_actual,hV.countP_eq]
    have hd : K.degree x=3 := (mem_triples7.mp hx).2
    simpa only [and_self,Hypergraph.degree] using hd
  have hpair (x : Nat) (hx : x∈T) (y : Nat) (hy : y∈T) (hne : x≠y) : overlap 10 (P x) (P y)=1 := by
    rw [←hVL,overlap_actual,hV.countP_eq]
    exact triple_pair_count_one hK hne (residual_10_triples_intersect hH ht hm hQ hQ4 hx hy)
  have hInj (x : Nat) (hx : x∈T) (y : Nat) (hy : y∈T) (he : P x=P y) : x=y := by
    by_cases hh : x=y
    · exact hh
    · have hc := hpair x hx y hy hh
      rw [←he,hdiag x hx] at hc
      contradiction
  have hT : T.Nodup := List.filter_sublist.nodup hK.1
  have hTL : T.length=t := by simpa only [T,K,triples7,degreeCountOn,List.countP_eq_length_filter] using hCount
  refine ⟨V,hV,hWord,?_⟩
  change MaskSystem t (V.map (load K)) (T.map P)
  refine ⟨(List.length_map (f:=P)).trans hTL,?_,?_,?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp hT).imp_of_mem (fun {x y} hx hy hne he=>hne (hInj x hx y hy he))
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have hb := physical_mask_lt x V
    rw [hVL] at hb
    exact ⟨hb,hdiag x hx⟩
  · intro p hp q hq hne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    exact hpair x hx y hy (fun h=>hne (congrArg P h))
  · intro i hi
    have hix : i<V.length := by simpa using hi
    rw [List.countP_map,List.getElem_map]
    calc
      _ = T.countP (fun x=>decide (x∈V[i])) := List.countP_congr (fun x _=>by
        change (P x).testBit i=true ↔ decide (x∈V[i])=true
        rw [physicalTripleMask_bit_at x V i hix])
      _ = _ := List.countP_eq_length_filter
#print axioms physical_456_mask_system
end ShanRankNineArithmetic.B51Geometry.FourSix
