import M2434CutLeaf144
import M2434CutLeaf145
import M2434CutLeaf146
import M2434CutLeaf147
import M2434CutLeaf148
import M2434CutLeaf149
import M2434CutLeaf150
import M2434CutLeaf151
import M2434CutLeaf152
import M2434CutLeaf153
import M2434CutLeaf154
import M2434CutLeaf155
import M2434CutLeaf156
import M2434CutLeaf157
import M2434CutLeaf158
import M2434CutLeaf159
namespace ShanDenseSemantics.FanoMinus.M2434Census
theorem range144 (i : Nat) (hl : 144 ≤ i) (hu : i < 160) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=144 ∨ i=145 ∨ i=146 ∨ i=147 ∨ i=148 ∨ i=149 ∨ i=150 ∨ i=151 ∨ i=152 ∨ i=153 ∨ i=154 ∨ i=155 ∨ i=156 ∨ i=157 ∨ i=158 ∨ i=159 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf144 hW
  · exact leaf145 hW
  · exact leaf146 hW
  · exact leaf147 hW
  · exact leaf148 hW
  · exact leaf149 hW
  · exact leaf150 hW
  · exact leaf151 hW
  · exact leaf152 hW
  · exact leaf153 hW
  · exact leaf154 hW
  · exact leaf155 hW
  · exact leaf156 hW
  · exact leaf157 hW
  · exact leaf158 hW
  · exact leaf159 hW
#print axioms range144
end ShanDenseSemantics.FanoMinus.M2434Census
