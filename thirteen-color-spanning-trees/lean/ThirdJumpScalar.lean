import Std
namespace ThirdJumpScalar
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def cap (s : Nat) : Nat := 2*(3*s*s/8)
def k (h : Nat) := 4*h+2
def n (h : Nat) := 13*h+6
def S (h : Nat) := 9*cap (k h)+4*((k h-1)*(k h-2))-(n h-1)*(n h-2)
def bout (h d : Nat) : Nat :=
  let s := k h-d
  min (cap s+cap (d+1)) (if s≤1 then 0 else (k h-1)*cap s/(s-1))
def through (h a : Nat) : Nat := a*(a-1)+cap (k h-a)
def LB (h d : Nat) := cap (k h)-bout h d
def LA (h a : Nat) := (k h-1)*(k h-2)-through h a
theorem ratio_cap : ∀ s t : Fin 55, 2≤t.val → t.val≤s.val → cap t.val*(s.val-1)≤cap s.val*(t.val-1) := by decide
theorem low_exists_test : ∀ h : Fin 14, 1≤h.val → 3*(k h.val-1)<n h.val-1 ∧ 26*k h.val*(k h.val-1)<n h.val*(n h.val-1+5*(k h.val-1)) := by decide
theorem slack_valid : ∀ h : Fin 14, 1≤h.val → (n h.val-1)*(n h.val-2)≤9*cap (k h.val)+4*((k h.val-1)*(k h.val-2)) := by decide
theorem outside_test : ∀ h : Fin 14, ∀ d : Fin 55, 1≤h.val → 1≤d.val → d.val<k h.val → LB h.val d.val≤S h.val → S h.val*d.val < (h.val+2)*LB h.val d.val := by decide
theorem through_r_test : ∀ h : Fin 14, ∀ a : Fin 55, 1≤h.val → h.val+2≤a.val → a.val+2≤k h.val → LA h.val a.val≤S h.val → S h.val*(k h.val-1-a.val)<(h.val+2)*LA h.val a.val := by decide
theorem through_test : ∀ h : Fin 14, ∀ d a : Fin 55, 1≤h.val → 1≤d.val → h.val+2≤a.val → a.val+1+d.val≤k h.val → LA h.val a.val≤S h.val → S h.val*d.val<(h.val+2)*LA h.val a.val := by
  intro h d a hh hd ha hka hL
  have hs := through_r_test h a hh ha (by omega) hL
  have hle : d.val ≤ k h.val-1-a.val := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hs
def C2 (x : Nat) := x*(x-1)/2
def D (p : Fin 3) := if p=0 then 1 else 2
def z (p : Fin 3) := if p=0 then 1 else if p=1 then 3 else 2
def E (h : Nat) (p : Fin 3) := if p=0 then 12*C2 (k h)+C2 (k h-1) else if p=1 then 12*C2 (k h)+C2 (k h-2) else 11*C2 (k h)+2*C2 (k h-1)
def K (h : Nat) (p : Fin 3) := 6*(n h-(2-D p))+10*(2-D p)
def lower (h : Nat) (p : Fin 3) := (78-K h p%78)*C2 (K h p/78)+(K h p%78)*C2 (K h p/78+1)
def H (h : Nat) (p : Fin 3) := ((n h-(2-D p))*(h-1)+2*z p+(2-D p)*((7*h+z p)/3))/2
def upper (h : Nat) (p : Fin 3) := 3*(E h p-C2 (n h)+z p+H h p)/2
theorem collision_test : ∀ h : Fin 14, ∀ p : Fin 3, 1≤h.val → C2 (n h.val)≤E h.val p ∧ upper h.val p<lower h.val p := by decide
#print axioms ratio_cap
#print axioms low_exists_test
#print axioms slack_valid
#print axioms outside_test
#print axioms through_test
#print axioms collision_test
end ThirdJumpScalar
