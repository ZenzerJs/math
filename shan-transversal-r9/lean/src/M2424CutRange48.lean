import M2424CutLeaf48
import M2424CutLeaf49
import M2424CutLeaf50
import M2424CutLeaf51
import M2424CutLeaf52
import M2424CutLeaf53
import M2424CutLeaf54
import M2424CutLeaf55
import M2424CutLeaf56
import M2424CutLeaf57
import M2424CutLeaf58
import M2424CutLeaf59
import M2424CutLeaf60
import M2424CutLeaf61
import M2424CutLeaf62
import M2424CutLeaf63
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range48 (i : Nat) (hl : 48 ≤ i) (hu : i < 64) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf48 hW
  · exact leaf49 hW
  · exact leaf50 hW
  · exact leaf51 hW
  · exact leaf52 hW
  · exact leaf53 hW
  · exact leaf54 hW
  · exact leaf55 hW
  · exact leaf56 hW
  · exact leaf57 hW
  · exact leaf58 hW
  · exact leaf59 hW
  · exact leaf60 hW
  · exact leaf61 hW
  · exact leaf62 hW
  · exact leaf63 hW
#print axioms range48
end ShanDenseSemantics.FanoMinus.M2424Census
