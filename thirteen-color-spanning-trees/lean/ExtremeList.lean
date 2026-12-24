import Std
import ListNormalize
import ExtremeTuple
open ListNormalize
namespace ExtremeList

theorem extractResidual (k : Int) (xs : List Int)
    (hb : bounded k xs) (hne : xs ≠ []) (hn : ¬twoInterior k xs) :
    ∃ r : Int, ∃ ys : List Int,
      2≤r ∧ r≤k ∧
      (∀ a ∈ ys, a=2 ∨ a=k) ∧
      (∀ a ∈ ys, a∈xs) ∧
      xs.length=ys.length+1 ∧ xs.sum=ys.sum+r ∧
      recipSum xs=recipSum ys+recip r := by
  classical
  by_cases hi : ∃ r∈xs, 2<r ∧ r<k
  · obtain ⟨r,hm,hr2,hrk⟩ := hi
    obtain ⟨p,q,he⟩ := List.mem_iff_append.mp hm
    subst xs
    refine ⟨r,p++q,by omega,by omega,?_,?_,?_,?_,?_⟩
    · intro a ha
      have ha0 : a∈p++r::q := by
        simp only [List.mem_append,List.mem_cons] at ha ⊢
        grind
      have hb0 := hb a ha0
      by_cases hai : 2<a ∧ a<k
      · exfalso
        apply hn
        rcases List.mem_append.mp ha with hp|hq
        · obtain ⟨p1,p2,hp'⟩ := List.mem_iff_append.mp hp
          refine ⟨p1,p2,q,a,r,?_,hai.1,hai.2,hr2,hrk⟩
          rw [hp'] <;> simp [List.append_assoc]
        · obtain ⟨q1,q2,hq'⟩ := List.mem_iff_append.mp hq
          refine ⟨p,q1,q2,r,a,?_,hr2,hrk,hai.1,hai.2⟩
          rw [hq'] <;> simp [List.append_assoc]
      · omega
    · intro a hm; simp only [List.mem_append,List.mem_cons] at hm ⊢; grind
    · simp [List.length_append]; omega
    · simp [List.sum_append]; omega
    · simp [recipSum,List.map_append,List.sum_append]
      grind
  · cases xs with
    | nil => contradiction
    | cons r ys =>
      have hr := hb r (by simp)
      refine ⟨r,ys,hr.1,hr.2,?_,?_,?_,?_,?_⟩
      · intro a ha
        have hb0 := hb a (by simp [ha])
        have hni : ¬(2<a ∧ a<k) := by
          intro h
          exact hi ⟨a,by simp [ha],h⟩
        omega
      · intro a ha; simp [ha]
      · simp
      · simp; omega
      · simp [recipSum]; grind

theorem endpointCounts (k : Int) (ys : List Int)
    (hb : ∀ a ∈ ys, a=2 ∨ a=k) :
    ∃ x y : Nat, ys.length=x+y ∧
      ys.sum=(x:Int)*k+2*(y:Int) ∧
      recipSum ys=(x:Rat)*recip k+(y:Rat)*recip 2 := by
  induction ys with
  | nil => exact ⟨0,0,by simp,by simp,by simp [recipSum] <;> grind⟩
  | cons a as ih =>
    obtain ⟨x,y,hl,hs,hr⟩ := ih (by
      intro b h
      exact hb b (by simp [h]))
    rcases hb a (by simp) with ha|ha
    · subst a
      refine ⟨x,y+1,?_,?_,?_⟩
      · simp; omega
      · simp [hs]; grind
      · simp [recipSum,List.sum_cons] at hr ⊢
        rw [hr]
        grind
    · subst a
      refine ⟨x+1,y,?_,?_,?_⟩
      · simp; omega
      · simp [hs]; grind
      · simp [recipSum,List.sum_cons] at hr ⊢
        rw [hr]
        grind

-- These theorems now connect the finite list and rational reciprocal sum
-- directly to the d=4 and d=5 envelopes, at the exact rank sum.
theorem localFourExact (h : Int) (xs : List Int) (hh : 2≤h)
    (hl : xs.length=4) (hb : bounded (4*h) xs)
    (hs : xs.sum=13*h+1+(xs.length:Int)) :
    recipSum xs ≤ 3*recip (4*h)+recip (h+5) := by
  obtain ⟨us,ul,usum,ur,ub,un⟩ := normalize (4*h) xs hb
  obtain ⟨r,vs,hr2,hrk,ve,_vm,vl,vsum,vr⟩ := extractResidual (4*h) us ub (by
    intro z; rw [z] at ul; simp at ul; omega) un
  obtain ⟨x,y,xyl,xys,xyr⟩ := endpointCounts (4*h) vs ve
  have hd : (x:Int)+(y:Int)+1=4 := by omega
  have hsum : (x:Int)*(4*h-1)+(y:Int)+(r-1)=13*h+1 := by
    have he : (x:Int)*(4*h-1)=(x:Int)*(4*h)-(x:Int) := by grind
    rw [he]
    omega
  obtain ⟨hx,hy,hr⟩ := ExtremeTuple.extremeFour h x y r hh (by omega) (by omega) hr2 hrk hd hsum
  have hx' : x=3 := by omega
  have hy' : y=0 := by omega
  rw [hx',hy'] at xyr
  rw [hr] at vr
  have he : recipSum us=3*recip (4*h)+recip (h+5) := by
    rw [vr,xyr]; simp; grind
  rwa [he] at ur

theorem localFiveExact (h : Int) (xs : List Int) (hh : 2≤h)
    (hl : xs.length=5) (hb : bounded (4*h) xs)
    (hs : xs.sum=13*h+1+(xs.length:Int)) :
    recipSum xs ≤ 3*recip (4*h)+recip (h+4)+recip 2 := by
  obtain ⟨us,ul,usum,ur,ub,un⟩ := normalize (4*h) xs hb
  obtain ⟨r,vs,hr2,hrk,ve,_vm,vl,vsum,vr⟩ := extractResidual (4*h) us ub (by
    intro z; rw [z] at ul; simp at ul; omega) un
  obtain ⟨x,y,xyl,xys,xyr⟩ := endpointCounts (4*h) vs ve
  have hd : (x:Int)+(y:Int)+1=5 := by omega
  have hsum : (x:Int)*(4*h-1)+(y:Int)+(r-1)=13*h+1 := by
    have he : (x:Int)*(4*h-1)=(x:Int)*(4*h)-(x:Int) := by grind
    rw [he]
    omega
  obtain ⟨hx,hy,hr⟩ := ExtremeTuple.extremeFive h x y r hh (by omega) (by omega) hr2 hrk hd hsum
  have hx' : x=3 := by omega
  have hy' : y=1 := by omega
  rw [hx',hy'] at xyr
  rw [hr] at vr
  have he : recipSum us=3*recip (4*h)+recip (h+4)+recip 2 := by
    rw [vr,xyr]; simp; grind
  rwa [he] at ur

#print axioms localFourExact
#print axioms localFiveExact
#print axioms extractResidual
#print axioms endpointCounts
end ExtremeList
