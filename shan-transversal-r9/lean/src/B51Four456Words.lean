import B51FourFourProfile
import B51FourFiveProfile
import B51ThreeActualModel
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common RainbowB49

/-- Ordered residual-line load words; sorting is only imposed within the displayed classes. -/
def canonicalWords (t : Nat) : List (List Nat) :=
  if t=6 then [[3,3,3,3,2,2,2,0,0,0]]
  else if t=5 then [[3,3,2,2,2,2,1,0,0,0]]
  else [[4,1,1,1,1,1,1,1,1,0], [3,2,2,2,1,1,1,0,0,0], [2,2,2,2,2,2,0,0,0,0]]

theorem counts_sum_four (K : Hypergraph) (L : List (List Nat)) (hm : ∀ e∈L,load K e≤4) :
    countLoad K L 0+countLoad K L 1+countLoad K L 2+countLoad K L 3+countLoad K L 4=L.length := by
  induction L with
  | nil => simp [countLoad]
  | cons e es ih =>
    have hh := ih (fun f hf=>hm f (List.mem_cons_of_mem _ hf))
    have hlim := hm e List.mem_cons_self
    have hval : load K e=0 ∨ load K e=1 ∨ load K e=2 ∨ load K e=3 ∨ load K e=4 := by omega
    rcases hval with p|p|p|p|p <;> simp_all [countLoad] <;> omega

def sig (K : Hypergraph) : List Nat := (List.range 5).map (countLoad K K.edges)

private theorem pick_word (K : Hypergraph) (w : List Nat) (hm : ∀ e∈K.edges, load K e≤4)
    (hw : ∀ n∈w, n≤4) (hs : sig K=(List.range 5).map (fun n=>w.count n)) :
    ∃ V : List (List Nat), V.Perm K.edges ∧ V.map (load K)=w := by
  apply permute_labels_for_word
  apply List.perm_iff_count.mpr
  intro n
  have hp : (K.edges.map (load K)).count n=countLoad K K.edges n := by
    rw [List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    simp
  rw [hp]
  by_cases hn : n<5
  · have hI : ∀ j<5, countLoad K K.edges j=w.count j := by
      change [countLoad K K.edges 0,countLoad K K.edges 1,countLoad K K.edges 2,countLoad K K.edges 3,countLoad K K.edges 4]=
        [w.count 0,w.count 1,w.count 2,w.count 3,w.count 4] at hs
      simp only [List.cons.injEq] at hs
      intro j hj
      have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
      obtain ⟨z,o,t,s,f,_⟩ := hs
      rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
    exact hI n hn
  · rw [List.count_eq_zero.mpr (fun he=>by have := hw n he; omega)]
    apply List.countP_eq_zero.mpr
    intro e he h
    have hb := hm e he
    have hh : load K e=n := decide_eq_true_eq.mp h
    omega

theorem physical_456_ordered_load_words {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4)
    {t : Nat} (hCount : degreeCountOn (clear H Q) (clear H Q).vertices 3=t)
    (hts : t=4 ∨ t=5 ∨ t=6) :
    let K := clear H Q
    ∃ V : List (List Nat), V.Perm K.edges ∧ V.map (load K)∈canonicalWords t := by
  let K := clear H Q
  have hT : (triples7 K).length=t := by
    simpa only [K,triples7,degreeCountOn,List.countP_eq_length_filter] using hCount
  obtain ⟨hK,hmK,_⟩ := residual_10_degree_le_three hH ht hm hQ hQ4
  have hm10 : K.edges.length=10 := hmK
  have hMeet := fun x (hx : x∈triples7 K) y (hy : y∈triples7 K) =>
    residual_10_triples_intersect hH ht hm hQ hQ4 hx hy
  have hBase (w : List Nat) (hw : w∈canonicalWords t) (hb : ∀ n∈w,n≤4)
      (hm' : ∀ e∈K.edges,load K e ≤4) (s : sig K=(List.range 5).map (fun n=>w.count n)) :
      ∃ V : List (List Nat), V.Perm K.edges ∧ V.map (load K)∈canonicalWords t := by
    obtain ⟨V,hVP,hV⟩ := pick_word K w hm' hb s
    exact ⟨V,hVP,hV ▸ hw⟩
  rcases hts with rfl|rfl|rfl
  · have H4 := (physical_four_profiles hH ht hm hQ hQ4 hCount).1
    change fourShape K at H4
    have hmax (e : List Nat) (_ : e∈K.edges) : load K e ≤4 := by
      simpa only [load,triplesOn,hT] using
        (List.filter_sublist : (triplesOn K e).Sublist (triples7 K)).length_le
    rcases H4 with ⟨p,q,r,s,u⟩|⟨p,q,r,s,u⟩|⟨p,q,r,s,u⟩
    · apply hBase [4,1,1,1,1,1,1,1,1,0] (by decide) (by decide) hmax
      change [_,_,_,_,_]=[1,8,0,0,1]; rw [p,q,r,s,u]
    · apply hBase [3,2,2,2,1,1,1,0,0,0] (by decide) (by decide) hmax
      change [_,_,_,_,_]=[3,3,3,1,0]; rw [p,q,r,s,u]
    · apply hBase [2,2,2,2,2,2,0,0,0,0] (by decide) (by decide) hmax
      change [_,_,_,_,_]=[4,0,6,0,0]; rw [p,q,r,s,u]
  · obtain ⟨r,q,p,_⟩ := physical_five_profile hH ht hm hQ hQ4 hCount
    have hmax (e : List Nat) (he : e∈K.edges) : load K e ≤3 :=
      five_triplesOn_le_three hK hmK (show 5≤(triples7 K).length by omega) hMeet he
    have hma (e : List Nat) (he : e∈K.edges) : load K e ≤4 := Nat.le_trans (hmax e he) (by decide)
    have h4 : countLoad K K.edges 4=0 := List.countP_eq_zero.mpr (fun e he h=>by
      have x : load K e=4 := decide_eq_true_eq.mp h; have := hmax e he; omega)
    have hh := counts_sum_four K K.edges hma
    have h1 : countLoad K K.edges 1=1 := p
    have h2 : countLoad K K.edges 2=4 := q
    have h3 : countLoad K K.edges 3=2 := r
    have h0 : countLoad K K.edges 0=3 := by omega
    apply hBase [3,3,2,2,2,2,1,0,0,0] (by decide) (by decide) hma
    change [_,_,_,_,_]=[3,1,4,2,0]; rw [h0,h1,h2,h3,h4]
  · obtain ⟨_,h2,h3,ho,h0⟩ := physical_six_profile hH ht hm hQ hQ4 hCount
    have hother : ∀ e∈K.edges, load K e=0 ∨ load K e=2 ∨ load K e=3 := ho
    have hm' (e : List Nat) (he : e∈K.edges) : load K e ≤4 := by rcases hother e he with h|h|h <;> omega
    have h1 : countLoad K K.edges 1=0 := List.countP_eq_zero.mpr (fun e he h=>by
      have x : load K e=1 := decide_eq_true_eq.mp h; rcases hother e he with g|g|g <;> omega)
    have h4 : countLoad K K.edges 4=0 := List.countP_eq_zero.mpr (fun e he h=>by
      have x : load K e=4 := decide_eq_true_eq.mp h; rcases hother e he with g|g|g <;> omega)
    apply hBase [3,3,3,3,2,2,2,0,0,0] (by decide) (by decide) hm'
    change [_,_,_,_,_]=[3,0,3,4,0]
    have hc2 : countLoad K K.edges 2=3 := h2
    have hc3 : countLoad K K.edges 3=4 := h3
    have hc0 : countLoad K K.edges 0=3 := h0
    rw [hc0,h1,hc2,hc3,h4]
#print axioms physical_456_ordered_load_words
end ShanRankNineArithmetic.B51Geometry.FourSix
