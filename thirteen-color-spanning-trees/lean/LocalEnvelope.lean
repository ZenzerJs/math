import Std
import ExtremeList
import LowerSum
open ListNormalize
namespace LocalEnvelope
def deficiency (xs : List Int) : Rat := 4-(xs.length:Rat)+recipSum xs

theorem sum_uniform (k : Int) (xs : List Int) (h : ∀ a∈xs, a=k) :
    xs.sum=k*(xs.length:Int) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha:=h a (by simp)
    have ht:=ih (by intro b hb; exact h b (by simp [hb]))
    simp [ha,ht]
    grind

theorem normalizedHasTwo (h : Int) (xs : List Int) (hh : 2≤h)
    (hl : 5<xs.length) (hb : bounded (4*h) xs)
    (hs : xs.sum=13*h+1+(xs.length:Int))
    (hn : ¬twoInterior (4*h) xs) : 2∈xs := by
  classical
  by_cases h2 : 2∈xs
  · exact h2
  · exfalso
    obtain ⟨r,vs,hr2,hrk,ve,vm,vl,vsum,vr⟩ := ExtremeList.extractResidual (4*h) xs hb (by
      intro z; rw [z] at hl; simp at hl) hn
    have hvs : ∀ a∈vs, a=4*h := by
      intro a ha
      rcases ve a ha with h2a|hka
      · subst a; exact False.elim (h2 (vm 2 ha))
      · exact hka
    have hsum:=sum_uniform (4*h) vs hvs
    have hmul : 5*(4*h-1) ≤ (vs.length:Int)*(4*h-1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have he : (vs.length:Int)*(4*h-1)=(4*h)*(vs.length:Int)-(vs.length:Int) := by grind
    rw [he] at hmul
    omega

theorem localHighExact (h : Int) (xs : List Int) (hh : 2≤h)
    (hl : 5≤xs.length) (hb : bounded (4*h) xs)
    (hs : xs.sum=13*h+1+(xs.length:Int)) :
    deficiency xs ≤ 3*recip (4*h)+recip (h+4)-recip 2 := by
  classical
  by_cases h5 : xs.length=5
  · have he := ExtremeList.localFiveExact h xs hh h5 hb hs
    unfold deficiency
    rw [h5]
    have h2 := Rat.mul_inv_cancel (2:Rat) (by decide)
    change (2:Rat)*recip 2=1 at h2
    simp only [Rat.natCast_ofNat]
    grind
  · obtain ⟨us,ul,usum,ur,ub,un⟩ := normalize (4*h) xs hb
    have ul5 : 5<us.length := by omega
    have usr : us.sum=13*h+1+(us.length:Int) := by omega
    have hasTwo := normalizedHasTwo h us hh ul5 ub usr un
    obtain ⟨p,q,heq⟩ := List.mem_iff_append.mp hasTwo
    let ts := p++q
    have tl : ts.length+1=us.length := by simp [ts,heq,List.length_append]; omega
    have tsum : ts.sum=us.sum-2 := by simp [ts,heq,List.sum_append]; omega
    have tb : bounded (4*h) ts := by
      intro a ha
      apply ub
      simp only [ts,List.mem_append] at ha
      rw [heq]; simp only [List.mem_append,List.mem_cons]
      grind
    have ha : ∃ a∈ts, a<4*h := by
      by_cases hex : ∃ a∈ts, a<4*h
      · exact hex
      · exfalso
        have allk : ∀ a∈ts, a=4*h := by
          intro a ham
          have h1 := (tb a ham).2
          by_cases h2 : a<4*h
          · exact False.elim (hex ⟨a,ham,h2⟩)
          · omega
        have he := sum_uniform (4*h) ts allk
        have hc := ExtremeTuple.roomAfterDelete h ts.length hh (by omega)
        have hd : (ts.length:Int)*(4*h-1)=(4*h)*(ts.length:Int)-(ts.length:Int) := by grind
        rw [hd] at hc
        omega
    obtain ⟨a,ham,hak⟩ := ha
    have ha2 := (tb a ham).1
    obtain ⟨p1,q1,hteq⟩ := List.mem_iff_append.mp ham
    let ys := (a+1)::(p1++q1)
    have yl : ys.length=ts.length := by simp [ys,hteq,List.length_append]; omega
    have hlt : ys.length<xs.length := by omega
    have ysum : ys.sum=ts.sum+1 := by simp [ys,hteq,List.sum_append]; omega
    have yr : ys.sum=13*h+1+(ys.length:Int) := by omega
    have yb : bounded (4*h) ys := by
      intro x hx
      simp only [ys,List.mem_cons,List.mem_append] at hx
      rcases hx with h0|h1|h2
      · subst x; omega
      · apply tb; rw [hteq]; simp [h1]
      · apply tb; rw [hteq]; simp [h2]
    have htrans : recip 2+recip a≤1+recip (a+1) := by
      have h1 : (2:Rat)≤(a:Rat) := by exact_mod_cast ha2
      have h2 := ReciprocalTransport.deleteTwo_transport (a:Rat) h1
      simpa [recip,Rat.intCast_add] using h2
    have hu : recipSum us=recip 2+recipSum ts := by
      simp [heq,ts,recipSum,List.map_append,List.sum_append]; grind
    have ht : recipSum ts=recip a+recipSum (p1++q1) := by
      simp [hteq,recipSum,List.map_append,List.sum_append]; grind
    have hy : recipSum ys=recip (a+1)+recipSum (p1++q1) := by
      simp [ys,recipSum]
    have hle : deficiency xs≤deficiency us := by
      unfold deficiency
      rw [ul]
      grind
    have hle2 : deficiency us≤deficiency ys := by
      unfold deficiency
      rw [hu,ht,hy]
      have hl' : us.length=ys.length+1 := by omega
      rw [hl',Rat.natCast_add]
      grind
    have hrec := localHighExact h ys hh (by omega) yb yr
    exact Rat.le_trans hle (Rat.le_trans hle2 hrec)
termination_by xs.length
decreasing_by exact hlt

theorem localFour (h : Int) (xs : List Int) (hh : 2≤h)
    (hl : xs.length=4) (hb : bounded (4*h) xs)
    (hs : 13*h+1+(xs.length:Int)≤xs.sum) :
    deficiency xs ≤ 3*recip (4*h)+recip (h+5) := by
  obtain ⟨ys,yl,ysum,yr,yb⟩ := LowerSum.lowerSum (4*h) (13*h+1+(xs.length:Int)) xs hb (by omega) hs
  have he : ys.sum=13*h+1+(ys.length:Int) := by omega
  have hy := ExtremeList.localFourExact h ys hh (by omega) yb he
  unfold deficiency
  rw [hl]
  simp only [Rat.natCast_ofNat]
  grind

theorem localHigh (h : Int) (xs : List Int) (hh : 2≤h)
    (hl : 5≤xs.length) (hmax : xs.length≤13) (hb : bounded (4*h) xs)
    (hs : 13*h+1+(xs.length:Int)≤xs.sum) :
    deficiency xs ≤ 3*recip (4*h)+recip (h+4)-recip 2 := by
  obtain ⟨ys,yl,ysum,yr,yb⟩ := LowerSum.lowerSum (4*h) (13*h+1+(xs.length:Int)) xs hb (by omega) hs
  have he : ys.sum=13*h+1+(ys.length:Int) := by omega
  have hy := localHighExact h ys hh (by omega) yb he
  have hle : deficiency xs≤deficiency ys := by
    unfold deficiency
    rw [yl]
    grind
  exact Rat.le_trans hle hy

#print axioms normalizedHasTwo
#print axioms localHighExact
#print axioms localFour
#print axioms localHigh
end LocalEnvelope
