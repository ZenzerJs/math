import Actual2549Cut
namespace ShanDenseSearch.Split2549
def children (L : List CutState) (i : Nat) : List CutState :=
  match L[i]? with
  | none => []
  | some s => frontier 4 1 s
def levels : List Nat → List CutState
  | [] => cells 1
  | i::is => children (levels is) i
theorem subcover {is : List Nat} (i : Nat)
    (h : ∀ j < (levels (i::is)).length, cutAt 4 (levels (i::is)) j = false) :
    cutAt 4 (levels is) i = false := by
  have a := cutAny_false h
  rw [levels,children] at a
  unfold cutAt
  cases hz : (levels is)[i]? with
  | none => rfl
  | some s => simp only [hz] at a; change cutEval 4 s = false; rw [← frontier_correct 4 1 s]; exact a
#print axioms subcover
end ShanDenseSearch.Split2549
