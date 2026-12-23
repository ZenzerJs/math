import M2425CutLeaf160
import M2425CutLeaf161
import M2425CutLeaf162
import M2425CutLeaf163
import M2425CutLeaf164
import M2425CutLeaf165
import M2425CutLeaf166
import M2425CutLeaf167
import M2425CutLeaf168
import M2425CutLeaf169
import M2425CutLeaf170
import M2425CutLeaf171
import M2425CutLeaf172
import M2425CutLeaf173
import M2425CutLeaf174
import M2425CutLeaf175
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range160 (i : Nat) (hl : 160 ≤ i) (hu : i < 176) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=160 ∨ i=161 ∨ i=162 ∨ i=163 ∨ i=164 ∨ i=165 ∨ i=166 ∨ i=167 ∨ i=168 ∨ i=169 ∨ i=170 ∨ i=171 ∨ i=172 ∨ i=173 ∨ i=174 ∨ i=175 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf160 hW
  · exact leaf161 hW
  · exact leaf162 hW
  · exact leaf163 hW
  · exact leaf164 hW
  · exact leaf165 hW
  · exact leaf166 hW
  · exact leaf167 hW
  · exact leaf168 hW
  · exact leaf169 hW
  · exact leaf170 hW
  · exact leaf171 hW
  · exact leaf172 hW
  · exact leaf173 hW
  · exact leaf174 hW
  · exact leaf175 hW
#print axioms range160
end ShanDenseSemantics.FanoMinus.M2425Census
