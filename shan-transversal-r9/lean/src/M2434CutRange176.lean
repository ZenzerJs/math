import M2434CutLeaf176
import M2434CutLeaf177
import M2434CutLeaf178
import M2434CutLeaf179
import M2434CutLeaf180
import M2434CutLeaf181
import M2434CutLeaf182
import M2434CutLeaf183
import M2434CutLeaf184
import M2434CutLeaf185
import M2434CutLeaf186
import M2434CutLeaf187
import M2434CutLeaf188
import M2434CutLeaf189
import M2434CutLeaf190
import M2434CutLeaf191
namespace ShanDenseSemantics.FanoMinus.M2434Census
theorem range176 (i : Nat) (hl : 176 ≤ i) (hu : i < 192) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=176 ∨ i=177 ∨ i=178 ∨ i=179 ∨ i=180 ∨ i=181 ∨ i=182 ∨ i=183 ∨ i=184 ∨ i=185 ∨ i=186 ∨ i=187 ∨ i=188 ∨ i=189 ∨ i=190 ∨ i=191 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf176 hW
  · exact leaf177 hW
  · exact leaf178 hW
  · exact leaf179 hW
  · exact leaf180 hW
  · exact leaf181 hW
  · exact leaf182 hW
  · exact leaf183 hW
  · exact leaf184 hW
  · exact leaf185 hW
  · exact leaf186 hW
  · exact leaf187 hW
  · exact leaf188 hW
  · exact leaf189 hW
  · exact leaf190 hW
  · exact leaf191 hW
#print axioms range176
end ShanDenseSemantics.FanoMinus.M2434Census
