import Capacity32
namespace UniversalCap
open ComponentEnvelope CrossCounts CrossSupply Capacity19 Capacity32

theorem two_mul_le_sq (a b : Nat) : 2*(a*b)≤a*a+b*b := by
  by_cases h:a≤b
  · let d:=b-a
    have he : b=a+d := by omega
    rw [he]
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_comm] <;> omega
  · let d:=a-b
    have he : a=b+d := by omega
    rw [he]
    simp [Nat.add_mul,Nat.mul_add,Nat.mul_comm] <;> omega

theorem universal_cross (l : List (Fin 4)) : cross l≤cap l.length := by
  let a:=counts l 0
  let b:=counts l 1
  let c:=counts l 2
  let d:=counts l 3
  let q:=l.length
  let P:=a*b+a*c+a*d+b*c+b*d+c*d
  let Q:=a*a+b*b+c*c+d*d
  have hs := countsum l
  rw [sum_fin4] at hs
  change a+b+c+d=q at hs
  have h1 : q-a=b+c+d := by omega
  have h2 : q-b=a+c+d := by omega
  have h3 : q-c=a+b+d := by omega
  have h4 : q-d=a+b+c := by omega
  have hcross : cross l=2*P := by
    unfold cross
    rw [sum_fin4]
    change a*(q-a)+b*(q-b)+c*(q-c)+d*(q-d)=2*P
    rw [h1,h2,h3,h4]
    unfold P
    simp [Nat.mul_add,Nat.add_mul,Nat.mul_comm] <;> omega
  have hsq : q*q=Q+2*P := by
    rw [←hs]
    unfold Q P
    simp [Nat.mul_add,Nat.add_mul,Nat.mul_comm] <;> omega
  have hab := two_mul_le_sq a b
  have hac := two_mul_le_sq a c
  have had := two_mul_le_sq a d
  have hbc := two_mul_le_sq b c
  have hbd := two_mul_le_sq b d
  have hcd := two_mul_le_sq c d
  have hc : 2*P≤3*Q := by unfold P Q; omega
  change cross l≤2*(3*q*q/8)
  have hmul : 3*q*q=3*(q*q) := by rw [Nat.mul_assoc]
  rw [hcross,hmul]
  omega

theorem cap_monotone (a b : Nat) (h : a≤b) : cap a≤cap b := by
  unfold cap
  have hs : a*a≤b*b := Nat.mul_le_mul h h
  have he : 3*a*a=3*(a*a) := Nat.mul_assoc _ _ _
  have he' : 3*b*b=3*(b*b) := Nat.mul_assoc _ _ _
  rw [he,he']
  omega

theorem cap_superadd_all (a b : Nat) : cap (a+1)+cap (b+1)≤cap (a+b+1) := by
  by_cases ha:a=0
  · subst a; simp [cap]
  · by_cases hb:b=0
    · subst b; simp [cap]
    · have hprod : 1≤a*b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ha hb)
      have hs : (a+1)*(a+1)+(b+1)*(b+1)≤(a+b+1)*(a+b+1) := by
        simp [Nat.mul_add,Nat.mul_comm] <;> omega
      unfold cap
      simp only [Nat.mul_assoc]
      omega

theorem cap_sum_all {A : Type} (l : List A) (r : A→Nat) :
    sn l (fun a=>cap (r a+1))≤cap (sn l r+1) := by
  induction l with
  | nil => simp [sn,cap]
  | cons a l ih =>
    have hc := cap_superadd_all (r a) (sn l r)
    change cap (r a+1)+sn l (fun a=>cap (r a+1))≤cap (r a+sn l r+1)
    omega

#print axioms universal_cross
#print axioms cap_superadd_all
#print axioms cap_sum_all
end UniversalCap
