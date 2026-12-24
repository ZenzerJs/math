import SecondJumpActual
namespace GeneralJumpScalar
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalCross UniversalCap

def slack (h : Nat) := 3*h*h
def charge (h q : Nat) := min (16*h*q) (4*slack h+1)

theorem cap_upper (s : Nat) : 4*cap s≤3*s*s := by unfold cap; omega
theorem cap_lower (s : Nat) : 3*s*s≤4*cap s+7 := by unfold cap; omega

theorem cap_linear (s : Nat) : 4*cap (s-1+1)≤(3*s+4)*(s-1) := by
  by_cases hs : s≤3
  · exact (show ∀ s : Fin 4,4*cap (s.val-1+1)≤(3*s.val+4)*(s.val-1) from by decide) ⟨s,by omega⟩
  · have he : s-1+1=s := by omega
    rw [he]
    have hp := cap_upper s
    let a := s-4
    have hsa : s=a+4 := by omega
    have h1 : 3*s*s≤(3*s+4)*(s-1) := by
      rw [hsa]
      have hl : a+4-1=a+3 := by omega
      rw [hl]
      grind
    exact Nat.le_trans hp h1

private theorem slack_expand (h : Nat) : 4*slack h=12*h*h := by unfold slack; grind

theorem outside_charge (h K q g : Nat) (hh : 5≤h) (hk : 4*h≤K) (hcase : 8≤h ∨ 4*h+3≤K) (hq : q≤K-1)
    (hgen : g≤cap K)
    (hsplit : g≤cap (K-q)+cap (q+1))
    (hlinear : 4*g≤(3*(K-q)+4)*(K-1)) :
    4*g+charge h q≤4*cap K := by
  by_cases hq0 : q=0
  · subst q; simp [charge]; omega
  · by_cases hsmall : q≤h
    · let a := K-q-1
      have ha : 3*h-1≤a := by unfold a; omega
      have hK : K=a+q+1 := by unfold a; omega
      have hS : K-q=a+1 := by omega
      have hu := cap_upper (K-q)
      have hv := cap_upper (q+1)
      have hl := cap_lower K
      have he : 3*K*K+3=3*(K-q)*(K-q)+3*(q+1)*(q+1)+6*q*a := by
        rw [hS,hK]
        grind
      have hA : 16*h+10≤6*a := by
        rcases hcase with hl|hl
        · omega
        · unfold a; omega
      have hm := Nat.mul_le_mul_right q hA
      rw [Nat.add_mul] at hm
      have h6 : (6*a)*q=6*q*a := by grind
      rw [h6] at hm
      have hq1 : 1≤q := by omega
      have hprod := Nat.mul_le_mul_left 10 hq1
      have hw : charge h q≤16*h*q := Nat.min_le_left _ _
      omega
    · have hq1 : h+1≤q := by omega
      have hq2 : 3*h+2≤3*q-1 := by omega
      have hk2 : 4*h-1≤K-1 := by omega
      have hmul := Nat.mul_le_mul hq2 hk2
      have hhpoly := slack_expand h
      have hp : 4*slack h+5≤(3*h+2)*(4*h-1) := by
        let a := h-1
        have he : h=a+1 := by unfold a; omega
        have h0 : 4*h-1=4*a+3 := by omega
        rw [h0,he]
        rw [he] at hhpoly
        simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hhpoly ⊢
        omega
      let a := K-q
      have hK : K=a+q := by unfold a; omega
      have he : (3*a+4)*(K-1)+(3*q-1)*(K-1)+3=3*K*K := by
        have hsum : (3*a+4)+(3*q-1)=3*K+3 := by rw [hK,Nat.mul_add]; omega
        rw [←Nat.add_mul,hsum]
        let b := K-1
        have he : K=b+1 := by unfold b; omega
        rw [he]
        grind
      have hl := cap_lower K
      have hw : charge h q≤4*slack h+1 := Nat.min_le_right _ _
      change 4*g≤(3*a+4)*(K-1) at hlinear
      omega

theorem through_charge (h K a g q : Nat) (hh : 5≤h) (hk : 4*h≤K)
    (ha : h+2≤a) (hak : a≤K-1) (hu : K-1-a≤3*h-1) (hq : q≤K-1-a)
    (hg : g≤a*(a-1)+cap (K-a)) :
    4*g+charge h q≤4*((K-1)*(K-2)) := by
  let r := K-1
  let u := r-a
  let b := a-1
  have hr : 4*h-1≤r := by unfold r; omega
  have he : r=a+u := by unfold u; omega
  have hA : a=b+1 := by unfold b; omega
  have hKa : K-a=u+1 := by unfold u r; omega
  have hr2 : K-2=r-1 := by unfold r; omega
  change 4*g+charge h q≤4*(r*(K-2))
  rw [hr2]
  by_cases hu0 : u=0
  · have hq0 : q=0 := by unfold u r at hu0; omega
    subst q; simp [charge]
    have ha' : a=r := by omega
    rw [hKa,hu0,ha'] at hg
    simp [cap] at hg
    omega
  · have hu1 : 1≤u := by omega
    have hu2 : u≤3*h-1 := hu
    have hq' : q≤u := hq
    let D := 8*b+u-2
    have hD : D+2=8*b+u := by unfold D b; omega
    have hDb : D+7*u+10=8*r := by rw [he,hA,Nat.mul_add,Nat.mul_add]; omega
    have hident : 4*(a*(a-1))+3*(u+1)*(u+1)+u*D=4*(r*(r-1))+3 := by
      have hmul := congrArg (u*·) hD
      rw [Nat.mul_add,Nat.mul_add] at hmul
      have h1 : r=b+u+1 := by omega
      have h2 : a-1=b := rfl
      have h3 : r-1=b+u := by omega
      rw [h2,h3,hA,h1]
      grind
    rw [hKa] at hg
    have hcap := cap_upper (u+1)
    have hbal : 4*g+u*D≤4*(r*(r-1))+3 := by omega
    by_cases huSmall : u<h
    · have hDlow : 16*h+3≤D := by omega
      have hm := Nat.mul_le_mul_right u hDlow
      rw [Nat.add_mul,Nat.mul_comm D u] at hm
      have h3 := Nat.mul_le_mul_left 3 hu1
      have hqbound := Nat.mul_le_mul_left (16*h) hq'
      have hw := Nat.min_le_left (16*h*q) (4*slack h+1)
      unfold charge
      omega
    · have hlarge : h≤u := by omega
      have hpoly := slack_expand h
      have hbudget : 4*slack h+4≤(12*h+1)*h := by
        rw [hpoly,Nat.add_mul]
        omega
      have hbig : 4*slack h+4≤u*D := by
        by_cases huMid : u≤2*h
        · have hDmid : 12*h+1≤D := by omega
          have hmul := Nat.mul_le_mul hDmid hlarge
          rw [Nat.mul_comm D u] at hmul
          omega
        · have hDhi : 12*h+1≤2*D := by omega
          have hmul := Nat.mul_le_mul hDhi (Nat.le_refl h)
          have hm := Nat.mul_le_mul_right D (show 2*h≤u by omega)
          have he : (2*D)*h=2*h*D := by grind
          rw [he] at hmul
          omega
      have hw := Nat.min_le_right (16*h*q) (4*slack h+1)
      unfold charge
      omega

#print axioms outside_charge
#print axioms through_charge
end GeneralJumpScalar
