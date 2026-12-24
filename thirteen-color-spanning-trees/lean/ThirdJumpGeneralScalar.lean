import ThirdJumpActual
import GeneralJumpScalar
namespace ThirdJumpGeneral
open ThirdJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree

theorem slack4 (h : Nat) (hh : 1≤h) : 4*slack h+8=12*h*h+28*h := by
  have hs : slack h+2=3*h*h+7*h := by unfold slack; omega
  have hm := congrArg (4*·) hs
  rw [Nat.mul_add,Nat.mul_add] at hm
  grind

theorem capk (h : Nat) : cap (k h)=12*h*h+12*h+2 := by
  unfold cap k
  have he : 3*(4*h+2)*(4*h+2)=8*(6*h*h+6*h+1)+4 := by grind
  rw [he]
  have hd : (8*(6*h*h+6*h+1)+4)/8=6*h*h+6*h+1 := by omega
  rw [hd]
  grind

theorem scalar_h (h : Nat) (hh : 14≤h) :
    1≤k h ∧ 3*(k h-1)<n h-1 ∧
    13*((2*k h)*(k h-1))<n h*((n h-1)+5*(k h-1)) ∧
    4*((k h-1)*(k h-2))+9*cap (k h)=(n h-1)*(n h-2)+slack h ∧
    4*slack h<coef h*(h+2) := by
  have hs : slack h+2=3*h*h+7*h := by unfold slack; omega
  have hcap := capk h
  rw [hcap]
  unfold n k coef at *
  have h1 : 4*h+2-1=4*h+1 := by omega
  have h2 : 4*h+2-2=4*h := by omega
  have h3 : 13*h+6-1=13*h+5 := by omega
  have h4 : 13*h+6-2=13*h+4 := by omega
  rw [h1,h2,h3,h4]
  have hm := congrArg (4*·) hs
  rw [Nat.mul_add,Nat.mul_add] at hm
  constructor
  · omega
  constructor
  · omega
  constructor
  · grind
  constructor
  · grind
  · grind

theorem scalar_through (h : Nat) (hh : 14≤h) (a : Nat) (ha : h+2≤a) (hak : a≤k h-1)
    (hfeas : (k h-1)*(k h-2)-(a*(a-1)+cap (k h-a))≤slack h) :
    coef h*(k h-1-a)≤4*((k h-1)*(k h-2)-(a*(a-1)+cap (k h-a))) := by
  let K:=k h
  let g:=a*(a-1)+cap (K-a)
  let r := K-1
  let u := r-a
  let b := a-1
  have hu : K-1-a≤3*h-1 := by unfold K k; omega
  have hg : g≤a*(a-1)+cap (K-a) := Nat.le_refl _
  have hpeak : g≤(K-1)*(K-2) := through_uniform_phi K a (by omega) hak
  have hfe : (K-1)*(K-2)-g≤slack h := hfeas
  have he : r=a+u := by unfold u; omega
  have hA : a=b+1 := by unfold b; omega
  have hKa : K-a=u+1 := by unfold u r; omega
  have hr2 : K-2=r-1 := by unfold r; omega
  change coef h*u≤4*(r*(K-2)-g)
  rw [hr2]
  by_cases hu0 : u=0
  · simp [hu0]
  · have hu1 : 1≤u := by omega
    have hu2 : u≤3*h-1 := hu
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
    have hcap := GeneralJumpScalar.cap_upper (u+1)
    have hbal : 4*g+u*D≤4*(r*(r-1))+3 := by omega
    have hR : r=4*h+1 := by unfold r K k; omega
    have hcoef : coef h=12*h+4 := by unfold coef; omega
    have hsl : 4*slack h+8=12*h*h+28*h := slack4 h (by omega)
    have hfe' : r*(r-1)-g≤slack h := by simpa [hr2] using hfe
    have hp' : g≤r*(r-1) := by simpa [hr2] using hpeak
    by_cases hsmall : u≤h+1
    · have hDlow : coef h+3≤D := by rw [hcoef]; omega
      have hm := Nat.mul_le_mul_right u hDlow
      rw [Nat.add_mul,Nat.mul_comm D u] at hm
      have h3 := Nat.mul_le_mul_left 3 hu1
      omega
    · exfalso
      have hlarge : h+2≤u := by omega
      have hlargeprod : 4*slack h+4≤u*D := by
        by_cases hmid : u≤2*h
        · have hDmid : 18*h-2≤D := by omega
          have hmul := Nat.mul_le_mul hlarge hDmid
          have hpoly : 4*slack h+4≤(h+2)*(18*h-2) := by
            let t:=h-1
            have ht:h=t+1:=by unfold t; omega
            rw [ht,show 18*(t+1)-2=18*t+16 by omega]
            rw [ht] at hsl
            grind
          exact Nat.le_trans hpoly hmul
        · have hDhi : 11*h+5≤D := by omega
          have hm := Nat.mul_le_mul (show 2*h≤u by omega) hDhi
          have hpoly : 4*slack h+4≤(2*h)*(11*h+5) := by
            let t:=h-1
            have ht:h=t+1:=by unfold t; omega
            rw [ht] at hsl ⊢
            grind
          exact Nat.le_trans hpoly hm
      omega

theorem scalar_outside (h : Nat) (hh : 14≤h) (q : Nat) (hq : q<k h)
    (hfeas : 4*cap (k h)-outsideSupply h q≤4*slack h) : coef h*q≤4*cap (k h)-outsideSupply h q := by
  let K:=k h
  let G:=outsideSupply h q
  have hK : K=4*h+2 := rfl
  have hcoef : coef h=12*h+4 := by unfold coef; omega
  have hsl : 4*slack h+8=12*h*h+28*h := slack4 h (by omega)
  have hsplit : G≤4*(cap (K-q)+cap (q+1)) := Nat.min_le_left _ _
  have hlinear : G≤(3*(K-q)+4)*(K-1) := Nat.min_le_right _ _
  have hlo := GeneralJumpScalar.cap_lower K
  let a:=K-q-1
  have hS : K-q=a+1 := by unfold a; omega
  have hKa : K=a+q+1 := by unfold a; omega
  have he : 3*K*K+3=3*(K-q)*(K-q)+3*(q+1)*(q+1)+6*q*a := by rw [hS,hKa]; grind
  have hu := GeneralJumpScalar.cap_upper (K-q)
  have hv := GeneralJumpScalar.cap_upper (q+1)
  have hbal : G+6*q*a≤4*cap K+10 := by omega
  change coef h*q≤4*cap K-G
  change 4*cap K-G≤4*slack h at hfeas
  by_cases hq0:q=0
  · simp [hq0]
  by_cases hsmall:q≤h+1
  · have ha : 3*h≤a := by unfold a; omega
    have he : coef h+10≤6*a := by rw [hcoef]; omega
    have hm := Nat.mul_le_mul_left q he
    rw [Nat.mul_add] at hm
    have hprod := Nat.mul_le_mul_left 10 (show 1≤q by omega)
    have hident : q*(6*a)=6*q*a := by grind
    rw [hident,Nat.mul_comm q (coef h)] at hm
    rw [Nat.mul_comm 10 q] at hprod
    omega
  · exfalso
    have hlarge : h+2≤q := by omega
    by_cases hmid:q≤2*h
    · have ha : 2*h+1≤a := by unfold a; omega
      have hm := Nat.mul_le_mul hlarge (show 12*h+6≤6*a by omega)
      have hi : q*(6*a)=6*q*a := by grind
      rw [hi] at hm
      have hp : 4*slack h+11≤(h+2)*(12*h+6) := by grind
      omega
    · let b:=K-q
      have hb : K=b+q := by unfold b; omega
      have he : (3*b+4)*(K-1)+(3*q-1)*(K-1)+3=3*K*K := by
        have hsum : (3*b+4)+(3*q-1)=3*K+3 := by rw [hb,Nat.mul_add]; omega
        rw [←Nat.add_mul,hsum]
        let v:=K-1
        have hk1 : K=v+1 := by unfold v; omega
        rw [hk1]; grind
      change G≤(3*b+4)*(K-1) at hlinear
      have hbal' : G+(3*q-1)*(K-1)≤4*cap K+4 := by omega
      have hm := Nat.mul_le_mul (show 6*h+2≤3*q-1 by omega) (show 4*h+1≤K-1 by omega)
      have hp : 4*slack h+5≤(6*h+2)*(4*h+1) := by
        have hm2 := Nat.mul_le_mul_left (12*h) (show 2≤h by omega)
        grind
      omega

#print axioms scalar_h
#print axioms scalar_through
#print axioms scalar_outside
end ThirdJumpGeneral
