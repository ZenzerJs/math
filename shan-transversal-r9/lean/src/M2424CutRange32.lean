import M2424CutLeaf32
import M2424CutLeaf33
import M2424CutLeaf34
import M2424CutLeaf35
import M2424CutLeaf36
import M2424CutLeaf37
import M2424CutLeaf38
import M2424CutLeaf39
import M2424CutLeaf40
import M2424CutLeaf41
import M2424CutLeaf42
import M2424CutLeaf43
import M2424CutLeaf44
import M2424CutLeaf45
import M2424CutLeaf46
import M2424CutLeaf47
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range32 (i : Nat) (hl : 32 ≤ i) (hu : i < 48) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf32 hW
  · exact leaf33 hW
  · exact leaf34 hW
  · exact leaf35 hW
  · exact leaf36 hW
  · exact leaf37 hW
  · exact leaf38 hW
  · exact leaf39 hW
  · exact leaf40 hW
  · exact leaf41 hW
  · exact leaf42 hW
  · exact leaf43 hW
  · exact leaf44 hW
  · exact leaf45 hW
  · exact leaf46 hW
  · exact leaf47 hW
#print axioms range32
end ShanDenseSemantics.FanoMinus.M2424Census
