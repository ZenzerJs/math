import UniversalExact
namespace SecondJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree

def n (h : Nat) := 13*h+3
def k (h : Nat) := 4*h+1
def coef (h : Nat) := min (4*(3*h-1)) (11*h+1)
def slack (h : Nat) := 3*h*h-h-2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_h : ∀ h : Fin 28, 2≤h.val →
    1≤k h.val ∧ 3*(k h.val-1)<n h.val-1 ∧
    13*((2*k h.val)*(k h.val-1))<n h.val*((n h.val-1)+5*(k h.val-1)) ∧
    4*(4*((k h.val-1)*(k h.val-2))+9*cap (k h.val))=
      4*((n h.val-1)*(n h.val-2))+4*slack h.val ∧
    4*slack h.val<coef h.val*(h.val+2) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_through : ∀ h : Fin 28, 2≤h.val → ∀ a : Fin 109,
    h.val+2≤a.val → a.val≤k h.val-1 →
    4*(a.val*(a.val-1)+cap (k h.val-a.val))+
      coef h.val*(k h.val-1-a.val)≤4*((k h.val-1)*(k h.val-2)) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_small_q : ∀ h : Fin 28, 2≤h.val → ∀ q : Fin 109,
    q.val<h.val →
    4*(cap (k h.val-q.val)+cap (q.val+1))+coef h.val*q.val≤4*cap (k h.val) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_large_q : ∀ h : Fin 28, 2≤h.val → ∀ q : Fin 109,
    h.val≤q.val → q.val≤k h.val-1 →
    (3*(k h.val-q.val)+4)*(k h.val-1)+coef h.val*q.val≤4*cap (k h.val) := by decide

theorem scalar_cap (s : Nat) (hs : s≤109) :
    4*cap (s-1+1)≤(3*s+4)*(s-1) := by
  exact (show ∀ s : Fin 110, 4*cap (s.val-1+1)≤(3*s.val+4)*(s.val-1) from by decide) ⟨s,by omega⟩

variable {N : Nat}

theorem exists_max_size (f : Fin N→Fin N) [NeZero N] : ∃ m,∀ l,size f l≤size f m := by
  classical
  have aux : ∀ L : List (Fin N), L≠[] → ∃ m∈L,∀ l∈L,size f l≤size f m := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro _
      by_cases hL : L=[]
      · subst L; exact ⟨a,by simp,by simp⟩
      · obtain ⟨m,hm,hmmax⟩ := ih hL
        by_cases ha : size f a≤size f m
        · refine ⟨m,by simp [hm],?_⟩
          intro l hl
          rcases List.mem_cons.mp hl with rfl|hl
          · exact ha
          · exact hmmax l hl
        · refine ⟨a,by simp,?_⟩
          intro l hl
          rcases List.mem_cons.mp hl with rfl|hl
          · omega
          · exact Nat.le_trans (hmmax l hl) (by omega)
  have hn : List.finRange N ≠ [] := by
    intro hh
    have he := congrArg List.length hh
    simp at he
    exact NeZero.ne N he
  obtain ⟨m,_,hm⟩ := aux (List.finRange N) hn
  exact ⟨m,fun l=>hm l (List.mem_finRange _)⟩

theorem main_positive (f : Fin N→Fin N) [NeZero N] (m : Fin N)
    (hm : ∀ l,size f l≤size f m) : 1≤size f m :=
  Nat.le_trans (size_pos f 0) (hm (f 0))

theorem outside_deficit (h : Fin 28) (hh : 2≤h.val) (f : Fin N→Fin N) [NeZero N]
    (hr : rank f≤k h.val-1) (X : List (Fin N)) (hX : X.Nodup) (p : Fin N→Fin 4)
    (m : Fin N) (hm : ∀ l,size f l≤size f m) :
    4*layerCross X p f+coef h.val*(k h.val-size f m)≤4*cap (k h.val) := by
  let K := k h.val
  let S := size f m
  let q := K-S
  change rank f≤K-1 at hr
  change 4*layerCross X p f+coef h.val*q≤4*cap K
  have hK : 1≤K := (scalar_h h hh).1
  have hK2 : K≤109 := by unfold K k; have := h.isLt; omega
  have hS : S≤K := size_bound f K hr hK m
  have hSpos : 1≤S := main_positive f m hm
  have hq : q≤K-1 := by unfold q; omega
  have hq109 : q<109 := by omega
  have hKS : K-q=S := by unfold q; omega
  by_cases hsmall : q<h.val
  · have hb := scalar_small_q h hh ⟨q,hq109⟩ hsmall
    change 4*(cap (K-q)+cap (q+1))+coef h.val*q≤4*cap K at hb
    rw [hKS] at hb
    have hrem := remainder_capK X hX p f m
    change sn (vs N) (fun l=>if l=m then 0 else orderedCross (bucketsOn X f l) p)≤cap (rank f-(S-1)+1) at hrem
    have hmono := cap_monotone (rank f-(S-1)+1) (q+1) (by unfold q; omega)
    have hbuck := bucket_capK X hX p f m
    change orderedCross (bucketsOn X f m) p≤cap (S-1+1) at hbuck
    have he : S-1+1=S := by omega
    rw [he] at hbuck
    have hs : layerCross X p f=orderedCross (bucketsOn X f m) p+sn (vs N) (fun l=>if l=m then 0 else orderedCross (bucketsOn X f l) p) := sn_split _ _
    omega
  · have hb := scalar_large_q h hh ⟨q,hq109⟩ (Nat.le_of_not_gt hsmall) hq
    change (3*(K-q)+4)*(K-1)+coef h.val*q≤4*cap K at hb
    rw [hKS] at hb
    have hl (l : Fin N) : 4*orderedCross (bucketsOn X f l) p≤(3*S+4)*(size f l-1) := by
      have h1 := bucket_capK X hX p f l
      have hsz := hm l
      have h2 := scalar_cap (size f l) (by omega)
      have h3 := Nat.mul_le_mul_right (size f l-1) (show 3*size f l+4≤3*S+4 by omega)
      omega
    have hs := sn_le (vs N) _ _ (fun l _=>hl l)
    rw [sn_mul,sn_mul,rank_sum] at hs
    change 4*layerCross X p f≤(3*S+4)*rank f at hs
    have he := Nat.mul_le_mul_left (3*S+4) hr
    omega

#print axioms scalar_h
#print axioms scalar_through
#print axioms scalar_small_q
#print axioms scalar_large_q
#print axioms outside_deficit
end SecondJump
