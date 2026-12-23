import M2424CutLeaf176
import M2424CutLeaf177
import M2424CutLeaf178
import M2424CutLeaf179
import M2424CutLeaf180
import M2424CutLeaf181
import M2424CutLeaf182
import M2424CutLeaf183
import M2424CutLeaf184
import M2424CutLeaf185
import M2424CutLeaf186
import M2424CutLeaf187
import M2424CutLeaf188
import M2424CutLeaf189
import M2424CutLeaf190
import M2424CutLeaf191
namespace ShanDenseSemantics.FanoMinus.M2424Census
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
end ShanDenseSemantics.FanoMinus.M2424Census
