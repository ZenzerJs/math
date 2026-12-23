import M2425CutLeaf0
import M2425CutLeaf1
import M2425CutLeaf2
import M2425CutLeaf3
import M2425CutLeaf4
import M2425CutLeaf5
import M2425CutLeaf6
import M2425CutLeaf7
import M2425CutLeaf8
import M2425CutLeaf9
import M2425CutLeaf10
import M2425CutLeaf11
import M2425CutLeaf12
import M2425CutLeaf13
import M2425CutLeaf14
import M2425CutLeaf15
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range0 (i : Nat) (hl : 0 ≤ i) (hu : i < 16) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf0 hW
  · exact leaf1 hW
  · exact leaf2 hW
  · exact leaf3 hW
  · exact leaf4 hW
  · exact leaf5 hW
  · exact leaf6 hW
  · exact leaf7 hW
  · exact leaf8 hW
  · exact leaf9 hW
  · exact leaf10 hW
  · exact leaf11 hW
  · exact leaf12 hW
  · exact leaf13 hW
  · exact leaf14 hW
  · exact leaf15 hW
#print axioms range0
end ShanDenseSemantics.FanoMinus.M2425Census
