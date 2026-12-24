import SmallLower
import TreeUpperRestriction
namespace SmallExact
open GeneralForest.Tree TreeUpperRestriction

def Exact (n t : Nat) : Prop :=
    (∀ colour : Colouring n 13, SymmetricColouring colour →
      ∃ c : Fin 13, ∃ R : Fin n → Fin n → Prop, GraphTree R ∧ t ≤ graphColourEdges colour c R) ∧
    (∃ colour : Colouring n 13, SymmetricColouring colour ∧
      ∀ c : Fin 13, ∀ R : Fin n → Fin n → Prop, GraphTree R → graphColourEdges colour c R ≤ t)

theorem exact_threshold (n : Nat) (hn : 3≤n)
    (hb : 13*(F n-1)*F n < n*(n-1)) : Exact n (F n) := by
  letI : NeZero n := ⟨by omega⟩
  have hd : 0<F n := by
    by_cases hl : n<13
    · have hdiv : n/13=0 := by omega
      have hmod : n%13=n := by omega
      simp [F,hdiv,hmod,show 1≤n by omega,hn]
      split <;> split <;> omega
    · have hdiv : 1≤n/13 := by omega
      simp only [F]
      split <;> split <;> split <;> split <;> omega
  constructor
  · intro colour hs
    have he : F n-1+1=F n := by omega
    have h := SmallLower.actual_lower colour hs (F n-1) (by rwa [he])
    simpa only [he] using h
  · exact upper_all n hn

theorem exact2 : Exact 2 1 := by
  constructor
  · exact SmallLower.small_2
  · exact upper_monotone (by decide) (by decide) (by decide) upper5

-- Exact list of all orders satisfying the pair-count test above.
def supported : List Nat := [3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,21,22,24,25,26,28,35,39]

theorem support_finite : ∀ n : Fin 52, (3≤n.val ∧ 13*(F n.val-1)*F n.val<n.val*(n.val-1)) ↔ n.val∈supported := by decide

theorem exact_supported (n : Nat) (hn : n∈supported) : Exact n (F n) := by
  have hn52 : n<52 := by
    have hh : ∀ n∈supported, n<52 := by decide
    exact hh n hn
  have hh := (support_finite ⟨n,hn52⟩).mpr hn
  exact exact_threshold n hh.1 hh.2

theorem base_coeff : ∀ s : Fin 13,
    0<F (52+s.val) ∧
    13*(F (52+s.val)-1)*F (52+s.val) ≥ (52+s.val)*(52+s.val-1) ∧
    52*((F (52+s.val)-1)+F (52+s.val)) ≥ 13*((52+s.val)+(52+s.val-1)) := by decide

theorem shift_F (k s : Nat) (hs : s<13) : F (13*k+52+s) = 4*k+F (52+s) := by
  have hd : (13*k+52+s)/13=k+4 := by omega
  have hm : (13*k+52+s)%13=s := by omega
  have hd' : (52+s)/13=4 := by omega
  have hm' : (52+s)%13=s := by omega
  simp only [F,hd,hm,hd',hm']
  split <;> split <;> split <;> split <;> omega

theorem polynomial_step (k a b c d : Nat)
    (h0 : c*d≤13*a*b) (h1 : 13*(c+d)≤52*(a+b)) :
    (13*k+c)*(13*k+d) ≤ 13*(4*k+a)*(4*k+b) := by
  have hk := Nat.mul_le_mul_right k h1
  have hlead : 169*(k*k) ≤ 208*(k*k) := Nat.mul_le_mul_right _ (by decide)
  have hl : (13*k+c)*(13*k+d) = 169*(k*k)+13*(c+d)*k+c*d := by
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] <;> omega
  have hr : 13*(4*k+a)*(4*k+b) = 208*(k*k)+52*(a+b)*k+13*a*b := by
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] <;> omega
  rw [hl,hr]
  omega

theorem large_not_supported (n : Nat) (hn : 52≤n) : n*(n-1) ≤ 13*(F n-1)*F n := by
  let k := n/13-4
  let s := n%13
  have hs : s<13 := by dsimp [s]; omega
  have he : n=13*k+52+s := by dsimp [k,s]; omega
  have hf := shift_F k s hs
  have hc := base_coeff ⟨s,hs⟩
  change 0<F (52+s) ∧ 13*(F (52+s)-1)*F (52+s) ≥ (52+s)*(52+s-1) ∧
    52*((F (52+s)-1)+F (52+s)) ≥ 13*((52+s)+(52+s-1)) at hc
  have hp := polynomial_step k (F (52+s)-1) (F (52+s)) (52+s) (52+s-1) (by omega) (by omega)
  have hn1 : n-1=13*k+(52+s-1) := by omega
  have hn2 : n=13*k+(52+s) := by omega
  have hf1 : F n=4*k+F (52+s) := by rw [he,hf]
  have hf2 : F n-1=4*k+(F (52+s)-1) := by omega
  rw [hf2,hf1,hn1,hn2]
  exact hp

theorem exact_test_iff (n : Nat) : (3≤n ∧ 13*(F n-1)*F n<n*(n-1)) ↔ n∈supported := by
  by_cases hn : n<52
  · exact support_finite ⟨n,hn⟩
  · have hh := large_not_supported n (by omega)
    have hfalse : ¬ (3≤n ∧ 13*(F n-1)*F n<n*(n-1)) := by omega
    have hmem : ¬n∈supported := by
      have hsmall : ∀ n∈supported,n<52 := by decide
      intro h
      exact hn (hsmall n h)
    simp [hfalse,hmem]

#print axioms exact_test_iff
#print axioms exact_threshold
#print axioms exact2
#print axioms exact_supported
end SmallExact
