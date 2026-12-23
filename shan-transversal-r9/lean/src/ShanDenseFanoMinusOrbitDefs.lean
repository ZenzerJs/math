import ShanDenseFanoMinusRows
import ShanDenseFanoMinusTurbo

namespace ShanDenseSemantics
namespace FanoMinus
open ShanDenseSearch

def prefixSlots (u : Nat) : List Slot :=
  (slotFamily (sixSeed u) ALabels FLabels).filter Prod.fst

def prefixGrow : List Slot → Nat → List Mask → List (List Mask)
  | _, 0, D => [D]
  | [], _+1, _ => []
  | (_,o)::tail, w+1, D =>
      prefixGrow tail (w+1) D ++
        (o.filter (fun t => D.all (linearPair t))).flatMap
          (fun t => prefixGrow tail w (D++[t]))

def prefixes (u w : Nat) : List (List Mask) := prefixGrow (prefixSlots u) w []

def reps21 : List (List Mask) := [[385],[448]]
def reps22 : List (List Mask) := [[385,642],[385,648],[385,704]]
def reps23 : List (List Mask) := [[385,642,772],[385,642,776],[385,642,832],[385,648,832]]
def reps33 : List (List Mask) := [[385,642,772],[385,642,776],[385,642,784],[385,642,832],[385,648,832],[385,656,800],[385,656,832],[386,644,784],[386,644,832],[386,656,832]]
def reps6 : Nat → Nat → List (List Mask)
  | 2, 1 => reps21
  | 2, 2 => reps22
  | 2, 3 => reps23
  | 3, 3 => reps33
  | _, _ => []


end FanoMinus
end ShanDenseSemantics

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
def OrbitCover : Prop :=
  ∀ {u w : Nat} {W : List Mask}, W ∈ prefixes u w →
    (u=2∧w=1) ∨ (u=2∧w=2) ∨ (u=2∧w=3) ∨ (u=3∧w=3) →
      ∃ B ∈ reps6 u w, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
        ((sixSeed u).map (renameMask f)).Perm (sixSeed u) ∧
        (W.map (renameMask f)).Perm B ∧ (∀ p : Label, (f p).val < 7 ↔ p.val < 7)
end ShanDenseSemantics.FanoMinus
