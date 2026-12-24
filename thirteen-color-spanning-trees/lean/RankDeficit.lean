import Std
namespace RankDeficit

-- Common positive denominator of the reciprocal upper envelopes:
-- D = 8 h (h+4)(h+5)
-- P/D = 3/(4h) + 1/(h+5)
-- Q/D = 3/(4h) + 1/(h+4) - 1/2
def D (h : Int) : Int := 8*h*(h+4)*(h+5)
def P (h : Int) : Int := 2*(h+4)*(7*h+15)
def Q (h : Int) : Int := 2*(h+5)*(12-h*(2*h+1))

theorem denominator_pos (h : Int) (hh : 2 ≤ h) : 0 < D h := by
  unfold D
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)

theorem numeratorP_nonneg (h : Int) (hh : 2 ≤ h) : 0 ≤ P h := by
  unfold P
  exact Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)

theorem numeratorQ_nonpos (h : Int) (hh : 3 ≤ h) : Q h ≤ 0 := by
  have he : 3 * (2*h+1) ≤ h*(2*h+1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hs : 12 - h*(2*h+1) ≤ 0 := by omega
  unfold Q
  exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg (by decide) (by omega)) hs

theorem envelopeP_strict (h : Int) (hh : 2 ≤ h) :
    12*h*P h < 21*D h := by
  have hp : 0 < 24*h*(h+4) := Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
  have hi : 7*h+15 < 7*(h+5) := by omega
  have z := Int.mul_lt_mul_of_pos_left hi hp
  have lhs : 12*h*P h = (24*h*(h+4))*(7*h+15) := by
    unfold P
    calc
      12*h*(2*(h+4)*(7*h+15)) = (12*2)*h*(h+4)*(7*h+15) := by ac_rfl
      _ = _ := by rfl
  have rhs : 21*D h = (24*h*(h+4))*(7*(h+5)) := by
    unfold D
    calc
      21*(8*h*(h+4)*(h+5)) = (21*8)*h*(h+4)*(h+5) := by ac_rfl
      _ = (24*7)*h*(h+4)*(h+5) := by rfl
      _ = _ := by ac_rfl
  rw [lhs, rhs]
  exact z

-- Input: t four-list vertices among n=13h+2, with t≤3k=12h.
-- This is the exact strict upper bound after multiplying by D.
theorem weighted_deficit_strict (h t : Int) (hh : 2 ≤ h)
    (ht : 0 ≤ t) (htcap : t ≤ 12*h) :
    t*P h+(13*h+2-t)*Q h < 21*D h := by
  by_cases h2 : h = 2
  · subst h
    have : t ≤ 24 := by omega
    unfold P Q D
    omega
  · have hh3 : 3 ≤ h := by omega
    have hp := numeratorP_nonneg h hh
    have hq := numeratorQ_nonpos h hh3
    have a : t*P h ≤ (12*h)*P h := Int.mul_le_mul_of_nonneg_right htcap hp
    have b : (13*h+2-t)*Q h ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq
    have c := envelopeP_strict h hh
    omega

-- If a scaled total is simultaneously bounded by these two expressions,
-- even a real/rational version is impossible. This integer form also
-- covers any integral scaled total; the envelope theorem itself needs
-- no integrality assumption on the actual total deficiency.
theorem incompatible_scaled_total (h t total : Int) (hh : 2 ≤ h)
    (ht : 0 ≤ t) (htcap : t ≤ 12*h)
    (hlower : 21*D h ≤ total)
    (hupper : total ≤ t*P h+(13*h+2-t)*Q h) : False := by
  have hc := weighted_deficit_strict h t hh ht htcap
  omega

#print axioms denominator_pos
#print axioms numeratorQ_nonpos
#print axioms weighted_deficit_strict
#print axioms incompatible_scaled_total
end RankDeficit
