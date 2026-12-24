import Std
namespace ExtremeTuple

-- An extreme tuple has x entries equal to k=4h, y entries equal
-- to 2, and one residual size r in [2,k]. If there is no interior
-- entry then one endpoint can be designated as the residual.
theorem extremeFour (h x y r : Int) (_hh : 2 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr2 : 2 ≤ r) (hrk : r ≤ 4*h)
    (hd : x+y+1 = 4)
    (hsum : x*(4*h-1)+y+(r-1)=13*h+1) :
    x=3 ∧ y=0 ∧ r=h+5 := by
  have casesX : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases casesX with h0|h1|h2|h3
  · subst x; omega
  · subst x; omega
  · subst x; omega
  · subst x; omega

theorem extremeFive (h x y r : Int) (hh : 2 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr2 : 2 ≤ r) (hrk : r ≤ 4*h)
    (hd : x+y+1 = 5)
    (hsum : x*(4*h-1)+y+(r-1)=13*h+1) :
    x=3 ∧ y=1 ∧ r=h+4 := by
  have casesX : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
  rcases casesX with h0|h1|h2|h3|h4
  · subst x; omega
  · subst x; omega
  · subst x; omega
  · subst x; omega
  · subst x; omega

-- In degree >5 an extreme tuple (with one designated residual)
-- must have a genuine size-2 endpoint, or the saturated entries
-- alone would exceed the prescribed rank sum.
theorem extremeHighHasTwo (h x y r : Int) (hh : 2 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hr2 : 2 ≤ r)
    (hd : 5 < x+y+1)
    (hsum : x*(4*h-1)+y+(r-1)=13*h+1) : 0 < y := by
  by_cases hy0 : y=0
  · have hx5 : 5 ≤ x := by omega
    have hm : 5*(4*h-1) ≤ x*(4*h-1) :=
      Int.mul_le_mul_of_nonneg_right hx5 (by omega)
    omega
  · omega

-- After deleting one size-2 component, at least one other size
-- must be unsaturated: the remaining rank sum n−2 is strictly
-- below d'*(k−1), since d'≥4.
theorem roomAfterDelete (h d' : Int) (hh : 2 ≤ h) (hd : 4 ≤ d') :
    13*h < d'*(4*h-1) := by
  have hm : 4*(4*h-1) ≤ d'*(4*h-1) :=
    Int.mul_le_mul_of_nonneg_right hd (by omega)
  omega

#print axioms extremeFour
#print axioms extremeFive
#print axioms extremeHighHasTwo
#print axioms roomAfterDelete
end ExtremeTuple
