import ShanDensePrefixOrbitBridge
namespace ShanDenseSemantics.FanoMinus.M2525Literal
open ShanDenseSearch
def r00 : List Mask := [641, 770, 1154, 2180, 3080]
def r01 : List Mask := [641, 776, 1154, 2180, 3073]
def r02 : List Mask := [641, 776, 1154, 2180, 3080]
def r03 : List Mask := [641, 770, 1154, 2184, 3088]
def r04 : List Mask := [641, 772, 1154, 2184, 3076]
def r05 : List Mask := [641, 772, 1154, 2184, 3088]
def r06 : List Mask := [641, 776, 1154, 2184, 3073]
def r07 : List Mask := [641, 776, 1154, 2184, 3076]
def r08 : List Mask := [641, 784, 1154, 2184, 3073]
def r09 : List Mask := [641, 784, 1154, 2184, 3076]
def r10 : List Mask := [641, 784, 1154, 2184, 3088]
def r11 : List Mask := [641, 770, 1160, 2192, 3074]
def r12 : List Mask := [641, 770, 1160, 2192, 3104]
def r13 : List Mask := [641, 776, 1160, 2192, 3073]
def r14 : List Mask := [641, 776, 1160, 2192, 3074]
def r15 : List Mask := [641, 800, 1160, 2192, 3073]
def r16 : List Mask := [641, 800, 1160, 2192, 3074]
def r17 : List Mask := [641, 800, 1160, 2192, 3104]
def r18 : List Mask := [385, 642, 1156, 2184, 3073]
def r19 : List Mask := [385, 642, 1156, 2184, 3088]
def r20 : List Mask := [385, 642, 772, 1156, 2184]
def r21 : List Mask := [385, 642, 776, 1156, 2184]
def r22 : List Mask := [385, 642, 784, 1156, 2184]
def r23 : List Mask := [385, 642, 1160, 2192, 3073]
def r24 : List Mask := [385, 642, 1160, 2192, 3076]
def r25 : List Mask := [385, 642, 1160, 2192, 3104]
def r26 : List Mask := [385, 648, 1154, 2192, 3073]
def r27 : List Mask := [385, 648, 1154, 2192, 3076]
def activeCandidates : List (List Mask) := [r00,r01,r02,r03,r04,r05,r06,r07,r08,r09,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27]
/-- Arithmetic suffix evaluation for one literal entry of the pilot table. -/
def eval25 (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboRun 5 old A 0 (25-5-2-5)
theorem activeCandidates_length : activeCandidates.length = 28 := rfl
end ShanDenseSemantics.FanoMinus.M2525Literal
