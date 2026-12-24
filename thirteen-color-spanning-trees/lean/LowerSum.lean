import Std
import ListNormalize
open ListNormalize
namespace LowerSum

theorem sum_le_uniform (k : Int) (xs : List Int)
    (hb : ∀ a∈xs, a≤k) : xs.sum≤k*(xs.length:Int) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have h1:=hb a (by simp)
    have h2:=ih (by intro b h; exact hb b (by simp [h]))
    simp only [List.sum_cons,List.length_cons,Int.natCast_succ]
    have he : k*((as.length:Int)+1)=k*(as.length:Int)+k := by grind
    rw [he]
    omega

theorem lowerSum (k target : Int) (xs : List Int) (hb : bounded k xs)
    (hmin : 2*(xs.length:Int)≤target) (hs : target≤xs.sum) :
    ∃ ys : List Int, ys.length=xs.length ∧ ys.sum=target ∧
      recipSum xs≤recipSum ys ∧ bounded k ys := by
  classical
  by_cases he : xs.sum=target
  · exact ⟨xs,rfl,he,Rat.le_refl,hb⟩
  · have h : ∃ a∈xs, 2<a := by
      by_cases hn : ∃ a∈xs, 2<a
      · exact hn
      · exfalso
        have h2 : ∀ a∈xs, a≤2 := by
          intro a ha
          by_cases h3 : 2<a
          · exact False.elim (hn ⟨a,ha,h3⟩)
          · omega
        have h4:=sum_le_uniform 2 xs h2
        omega
    obtain ⟨a,ha,ha2⟩ := h
    have hak:= (hb a ha).2
    obtain ⟨p,q,heq⟩ := List.mem_iff_append.mp ha
    let ys := (a-1)::(p++q)
    have yl : ys.length=xs.length := by simp [ys,heq,List.length_append]; omega
    have ysum : ys.sum=xs.sum-1 := by simp [ys,heq,List.sum_append]; omega
    have ybound : bounded k ys := by
      intro b h
      simp only [ys,List.mem_cons,List.mem_append] at h
      rcases h with h0|hp|hq
      · subst b; omega
      · apply hb; rw [heq]; simp [hp]
      · apply hb; rw [heq]; simp [hq]
    have yr : recipSum xs≤recipSum ys := by
      have h1 : (0:Rat)<((a-1:Int):Rat) := by exact_mod_cast (show 0<a-1 by omega)
      have h2 : ((a-1:Int):Rat)≤(a:Rat) := by exact_mod_cast (show a-1≤a by omega)
      have h3 := ReciprocalTransport.inv_antitone _ _ h1 h2
      change recip a ≤ recip (a-1) at h3
      simp [ys,heq,recipSum,List.map_append,List.sum_append]
      grind
    have ytarget : target≤ys.sum := by omega
    have mmin : 2*(ys.length:Int)≤target := by rw [yl]; exact hmin
    have hsmall : (ys.sum-target).toNat < (xs.sum-target).toNat := by omega
    obtain ⟨zs,zl,zsum,zr,zb⟩ := lowerSum k target ys ybound mmin ytarget
    exact ⟨zs,zl.trans yl,zsum,Rat.le_trans yr zr,zb⟩
termination_by (xs.sum-target).toNat
decreasing_by exact hsmall

#print axioms lowerSum
end LowerSum
