import Std
import ReciprocalTransport
namespace ListNormalize

def recip (a : Int) : Rat := (a : Rat)⁻¹
def recipSum (xs : List Int) : Rat := (xs.map recip).sum
def cost (k a : Int) : Nat := (k*k - a*a).toNat
def potential (k : Int) (xs : List Int) : Nat := (xs.map (cost k)).sum
def bounded (k : Int) (xs : List Int) : Prop := ∀ a ∈ xs, 2 ≤ a ∧ a ≤ k
def twoInterior (k : Int) (xs : List Int) : Prop :=
  ∃ (p q r : List Int) (a b : Int),
    xs = p ++ a :: q ++ b :: r ∧ 2 < a ∧ a < k ∧ 2 < b ∧ b < k

theorem cost_nonneg (k a : Int) (ha2 : 2 ≤ a) (hak : a ≤ k) :
    0 ≤ k*k-a*a := by
  have hz := Int.mul_nonneg (show 0≤k-a by omega) (show 0≤k+a by omega)
  have he : (k-a)*(k+a) = k*k-a*a := by grind
  rwa [he] at hz

theorem square_step (k a b : Int) (ha2 : 2<a) (hak : a<k)
    (hb2 : 2<b) (hbk : b<k) (hab : a≤b) :
    cost k (a-1) + cost k (b+1) < cost k a + cost k b := by
  have h1 := Int.toNat_of_nonneg (cost_nonneg k a (by omega) (by omega))
  have h2 := Int.toNat_of_nonneg (cost_nonneg k b (by omega) (by omega))
  have h3 := Int.toNat_of_nonneg (cost_nonneg k (a-1) (by omega) (by omega))
  have h4 := Int.toNat_of_nonneg (cost_nonneg k (b+1) (by omega) (by omega))
  have he : (k*k-a*a)+(k*k-b*b) =
      (k*k-(a-1)*(a-1))+(k*k-(b+1)*(b+1))+2*(b-a+1) := by grind
  unfold cost
  omega

theorem reciprocal_step (a b : Int) (ha : 2≤a) (hab : a≤b) :
    recip a + recip b ≤ recip (a-1) + recip (b+1) := by
  have h1 : (2 : Rat) ≤ (a : Rat) := by exact_mod_cast ha
  have h2 : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.mpr hab
  have h := ReciprocalTransport.interior_transfer (a:Rat) (b:Rat) h1 h2
  simpa [recip, Rat.intCast_sub, Rat.intCast_add] using h

-- A single pair transfer can rearrange the unaffected entries freely.
theorem decrease (k : Int) (p q r : List Int) (a b : Int)
    (ha2 : 2<a) (hak : a<k) (hb2 : 2<b) (hbk : b<k)
    (hbnd : bounded k (p ++ a :: q ++ b :: r)) :
    ∃ ys : List Int,
      ys.length = (p ++ a :: q ++ b :: r).length ∧
      ys.sum = (p ++ a :: q ++ b :: r).sum ∧
      recipSum (p ++ a :: q ++ b :: r) ≤ recipSum ys ∧
      bounded k ys ∧
      potential k ys < potential k (p ++ a :: q ++ b :: r) := by
  have hrest : bounded k (p++q++r) := by
    intro x hx
    apply hbnd
    simp only [List.mem_append,List.mem_cons] at hx ⊢
    grind
  by_cases hab : a≤b
  · let ys := (a-1)::(b+1)::(p++q++r)
    refine ⟨ys, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ys, List.length_append]; omega
    · simp [ys, List.sum_append]; omega
    · have hs := reciprocal_step a b (by omega) hab
      simp [ys, recipSum, List.map_append, List.sum_append]
      grind
    · intro x hx
      simp only [ys,List.mem_cons] at hx
      rcases hx with h|h|h
      · subst x; omega
      · subst x; omega
      · exact hrest x h
    · have hs := square_step k a b ha2 hak hb2 hbk hab
      simp [ys,potential,List.map_append,List.sum_append]
      omega
  · have hba : b≤a := by omega
    let ys := (b-1)::(a+1)::(p++q++r)
    refine ⟨ys, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ys, List.length_append]; omega
    · simp [ys, List.sum_append]; omega
    · have hs := reciprocal_step b a (by omega) hba
      simp [ys, recipSum, List.map_append, List.sum_append]
      grind
    · intro x hx
      simp only [ys,List.mem_cons] at hx
      rcases hx with h|h|h
      · subst x; omega
      · subst x; omega
      · exact hrest x h
    · have hs := square_step k b a hb2 hbk ha2 hak hba
      simp [ys,potential,List.map_append,List.sum_append]
      omega

theorem normalize (k : Int) (xs : List Int) (hbnd : bounded k xs) :
    ∃ ys : List Int, ys.length=xs.length ∧ ys.sum=xs.sum ∧
      recipSum xs ≤ recipSum ys ∧ bounded k ys ∧ ¬twoInterior k ys := by
  classical
  by_cases hbad : twoInterior k xs
  · obtain ⟨p,q,r,a,b,he,ha2,hak,hb2,hbk⟩ := hbad
    subst xs
    obtain ⟨ys,hl,hs,hr,hb,hpot⟩ := decrease k p q r a b ha2 hak hb2 hbk hbnd
    obtain ⟨zs,zl,zs1,zr,zb,zn⟩ := normalize k ys hb
    exact ⟨zs,zl.trans hl,zs1.trans hs,Rat.le_trans hr zr,zb,zn⟩
  · exact ⟨xs,rfl,rfl,Rat.le_refl,hbnd,hbad⟩
termination_by potential k xs

#print axioms square_step
#print axioms reciprocal_step
#print axioms normalize
end ListNormalize
