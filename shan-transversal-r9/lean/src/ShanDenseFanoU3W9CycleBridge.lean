import ShanDenseFanoU3W9Cycle
import ShanDenseFanoU3W9SnapshotSupport

namespace ShanDenseSearch

def cycleStateU3 (m : Nat) (p : Mask → Bool) : CutState :=
  let L := rowslotsU3W9.map (fun (k,o) => (k,o.filter p))
  let L := L.map (fun (k,o) => (k,o.filter (admissible 4 seedU3W9)))
  {fuel := L.length, old := seedU3W9, slots := L, nf := 9, na := m-16}

theorem lowRun_eq_state (m : Nat) : lowRunU3 m = cutEval 4 (cycleStateU3 m lowAcceptU3) := rfl
theorem highRun_eq_state (m : Nat) : highRunU3 m = cutEval 4 (cycleStateU3 m highAcceptU3) := rfl

theorem lowOwnerEqU3 {m : Nat} (hm : m = 24 ∨ m = 25) :
    frontier 4 2 (cycleStateU3 m lowAcceptU3) = ownerCutU3W9 m 1 1 := by
  rcases hm with rfl|rfl <;> decide +kernel

theorem lowRun_false_from_ownerU3 {m : Nat} (hm : m = 24 ∨ m = 25)
    (h : cutAt 4 (canonCutU3W9 m 1) 1 = false) : lowRunU3 m = false := by
  rw [lowRun_eq_state, ← frontier_correct 4 2, lowOwnerEqU3 hm,
    ownerCutU3W9_correct]
  exact h

def highCutU3 (m d : Nat) : List CutState := frontier 4 d (cycleStateU3 m highAcceptU3)

theorem complete_highCutU3 {m : Nat} (d : Nat)
    (h : ∀ i < (highCutU3 m d).length, cutAt 4 (highCutU3 m d) i = false) :
    highRunU3 m = false := by
  rw [highRun_eq_state, ← frontier_correct 4 d]
  exact cutAny_false h

#print axioms lowOwnerEqU3
#print axioms lowRun_false_from_ownerU3
#print axioms complete_highCutU3
end ShanDenseSearch

