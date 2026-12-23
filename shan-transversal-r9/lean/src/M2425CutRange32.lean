import M2425CutLeaf32
import M2425CutLeaf33
import M2425CutLeaf34
import M2425CutLeaf35
import M2425CutLeaf36
import M2425CutLeaf37
import M2425CutLeaf38
import M2425CutLeaf39
import M2425CutLeaf40
import M2425CutLeaf41
import M2425CutLeaf42
import M2425CutLeaf43
import M2425CutLeaf44
import M2425CutLeaf45
import M2425CutLeaf46
import M2425CutLeaf47
namespace ShanDenseSemantics.FanoMinus.M2425Census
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
end ShanDenseSemantics.FanoMinus.M2425Census
