import M2434CutLeaf64
import M2434CutLeaf65
import M2434CutLeaf66
import M2434CutLeaf67
import M2434CutLeaf68
import M2434CutLeaf69
import M2434CutLeaf70
import M2434CutLeaf71
import M2434CutLeaf72
import M2434CutLeaf73
import M2434CutLeaf74
import M2434CutLeaf75
import M2434CutLeaf76
import M2434CutLeaf77
import M2434CutLeaf78
import M2434CutLeaf79
namespace ShanDenseSemantics.FanoMinus.M2434Census
theorem range64 (i : Nat) (hl : 64 ≤ i) (hu : i < 80) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=64 ∨ i=65 ∨ i=66 ∨ i=67 ∨ i=68 ∨ i=69 ∨ i=70 ∨ i=71 ∨ i=72 ∨ i=73 ∨ i=74 ∨ i=75 ∨ i=76 ∨ i=77 ∨ i=78 ∨ i=79 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf64 hW
  · exact leaf65 hW
  · exact leaf66 hW
  · exact leaf67 hW
  · exact leaf68 hW
  · exact leaf69 hW
  · exact leaf70 hW
  · exact leaf71 hW
  · exact leaf72 hW
  · exact leaf73 hW
  · exact leaf74 hW
  · exact leaf75 hW
  · exact leaf76 hW
  · exact leaf77 hW
  · exact leaf78 hW
  · exact leaf79 hW
#print axioms range64
end ShanDenseSemantics.FanoMinus.M2434Census
