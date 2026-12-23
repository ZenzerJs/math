import M2425CutLeaf80
import M2425CutLeaf81
import M2425CutLeaf82
import M2425CutLeaf83
import M2425CutLeaf84
import M2425CutLeaf85
import M2425CutLeaf86
import M2425CutLeaf87
import M2425CutLeaf88
import M2425CutLeaf89
import M2425CutLeaf90
import M2425CutLeaf91
import M2425CutLeaf92
import M2425CutLeaf93
import M2425CutLeaf94
import M2425CutLeaf95
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range80 (i : Nat) (hl : 80 ≤ i) (hu : i < 96) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=80 ∨ i=81 ∨ i=82 ∨ i=83 ∨ i=84 ∨ i=85 ∨ i=86 ∨ i=87 ∨ i=88 ∨ i=89 ∨ i=90 ∨ i=91 ∨ i=92 ∨ i=93 ∨ i=94 ∨ i=95 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf80 hW
  · exact leaf81 hW
  · exact leaf82 hW
  · exact leaf83 hW
  · exact leaf84 hW
  · exact leaf85 hW
  · exact leaf86 hW
  · exact leaf87 hW
  · exact leaf88 hW
  · exact leaf89 hW
  · exact leaf90 hW
  · exact leaf91 hW
  · exact leaf92 hW
  · exact leaf93 hW
  · exact leaf94 hW
  · exact leaf95 hW
#print axioms range80
end ShanDenseSemantics.FanoMinus.M2425Census
