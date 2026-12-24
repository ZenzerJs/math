import Std
namespace ReciprocalTransport

theorem inv_antitone (a b : Rat) (ha : 0 < a) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have ac := Rat.mul_inv_cancel a (Rat.ne_of_gt ha)
  have bc := Rat.mul_inv_cancel b (Rat.ne_of_gt hb)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos ha hb)
  have h1 : b⁻¹*(a*b)=a := by
    calc
      _ = (b*b⁻¹)*a := by grind
      _ = a := by rw [bc, Rat.one_mul]
  have h2 : a⁻¹*(a*b)=b := by
    calc
      _ = (a*a⁻¹)*b := by grind
      _ = b := by rw [ac, Rat.one_mul]
  rw [h1,h2]
  exact hab

-- This is the ordinary pair transfer used to move a bounded tuple
-- to its extreme (all but at most one component at a boundary).
theorem interior_transfer (a b : Rat) (ha : 2 ≤ a) (hab : a ≤ b) :
    a⁻¹ + b⁻¹ ≤ (a-1)⁻¹ + (b+1)⁻¹ := by
  have ap : 0 < a := by grind
  have bp : 0 < b := by grind
  have am : 0 < a-1 := by grind
  have bq : 0 < b+1 := by grind
  have hp : 0 < a*b*((a-1)*(b+1)) :=
    Rat.mul_pos (Rat.mul_pos ap bp) (Rat.mul_pos am bq)
  have ac := Rat.mul_inv_cancel a (Rat.ne_of_gt ap)
  have bc := Rat.mul_inv_cancel b (Rat.ne_of_gt bp)
  have amc := Rat.mul_inv_cancel (a-1) (Rat.ne_of_gt am)
  have bqc := Rat.mul_inv_cancel (b+1) (Rat.ne_of_gt bq)
  have hs : 0 ≤ (a+b)*(b-a+1) := Rat.mul_nonneg (by grind) (by grind)
  let z := a*b*((a-1)*(b+1))
  have l1 : a⁻¹*z=b*((a-1)*(b+1)) := by
    unfold z
    calc
      _ = (a*a⁻¹)*b*((a-1)*(b+1)) := by grind
      _ = _ := by rw [ac, Rat.one_mul]
  have l2 : b⁻¹*z=a*((a-1)*(b+1)) := by
    unfold z
    calc
      _ = (b*b⁻¹)*a*((a-1)*(b+1)) := by grind
      _ = _ := by rw [bc, Rat.one_mul]
  have r1 : (a-1)⁻¹*z=(b+1)*(a*b) := by
    unfold z
    calc
      _ = ((a-1)*(a-1)⁻¹)*(b+1)*(a*b) := by grind
      _ = _ := by rw [amc, Rat.one_mul]
  have r2 : (b+1)⁻¹*z=(a-1)*(a*b) := by
    unfold z
    calc
      _ = ((b+1)*(b+1)⁻¹)*(a-1)*(a*b) := by grind
      _ = _ := by rw [bqc, Rat.one_mul]
  apply Rat.le_of_mul_le_mul_right _ hp
  change (a⁻¹+b⁻¹)*z ≤ ((a-1)⁻¹+(b+1)⁻¹)*z
  rw [Rat.add_mul, Rat.add_mul,l1,l2,r1,r2]
  calc
    b*((a-1)*(b+1))+a*((a-1)*(b+1)) ≤
      (b*((a-1)*(b+1))+a*((a-1)*(b+1))) + (a+b)*(b-a+1) := by grind
    _ = (b+1)*(a*b)+(a-1)*(a*b) := by grind

-- The deletion step for d>5: remove a component of size two,
-- increment another with size a≥2, and account for the +1 in 4-d.
theorem deleteTwo_transport (a : Rat) (ha : 2 ≤ a) :
    (2 : Rat)⁻¹ + a⁻¹ ≤ 1 + (a+1)⁻¹ := by
  have h1 := inv_antitone 2 a (by decide) ha
  have h2 := Rat.mul_inv_cancel (2 : Rat) (by decide)
  have hsum : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by grind
  have hn : 0 ≤ (a+1)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
  have h3 : (2 : Rat)⁻¹+a⁻¹ ≤ (2 : Rat)⁻¹+(2 : Rat)⁻¹ := Rat.add_le_add_left.mpr h1
  rw [hsum] at h3
  grind

#print axioms inv_antitone
#print axioms interior_transfer
#print axioms deleteTwo_transport
end ReciprocalTransport
