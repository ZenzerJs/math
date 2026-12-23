import M2434CutLeaf224
import M2434CutLeaf225
import M2434CutLeaf226
import M2434CutLeaf227
import M2434CutLeaf228
import M2434CutLeaf229
import M2434CutLeaf230
import M2434CutLeaf231
import M2434CutLeaf232
import M2434CutLeaf233
import M2434CutLeaf234
import M2434CutLeaf235
import M2434CutLeaf236
import M2434CutLeaf237
import M2434CutLeaf238
import M2434CutLeaf239
namespace ShanDenseSemantics.FanoMinus.M2434Census
theorem range224 (i : Nat) (hl : 224 ≤ i) (hu : i < 240) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=224 ∨ i=225 ∨ i=226 ∨ i=227 ∨ i=228 ∨ i=229 ∨ i=230 ∨ i=231 ∨ i=232 ∨ i=233 ∨ i=234 ∨ i=235 ∨ i=236 ∨ i=237 ∨ i=238 ∨ i=239 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf224 hW
  · exact leaf225 hW
  · exact leaf226 hW
  · exact leaf227 hW
  · exact leaf228 hW
  · exact leaf229 hW
  · exact leaf230 hW
  · exact leaf231 hW
  · exact leaf232 hW
  · exact leaf233 hW
  · exact leaf234 hW
  · exact leaf235 hW
  · exact leaf236 hW
  · exact leaf237 hW
  · exact leaf238 hW
  · exact leaf239 hW
#print axioms range224
end ShanDenseSemantics.FanoMinus.M2434Census
