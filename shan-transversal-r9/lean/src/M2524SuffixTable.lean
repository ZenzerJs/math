import M2424PruneExact
namespace ShanDenseSemantics.FanoMinus.M2524
open ShanDenseSearch
def r00 : List Mask := [769, 1153, 2178, 3080]
def r01 : List Mask := [772, 1153, 2178, 3076]
def r02 : List Mask := [772, 1153, 2178, 3080]
def r03 : List Mask := [776, 1153, 2178, 3076]
def r04 : List Mask := [776, 1153, 2178, 3080]
def r05 : List Mask := [769, 1153, 2184, 3088]
def r06 : List Mask := [770, 1153, 2184, 3074]
def r07 : List Mask := [770, 1153, 2184, 3088]
def r08 : List Mask := [641, 770, 2178, 3080]
def r09 : List Mask := [641, 772, 2178, 3076]
def r10 : List Mask := [641, 772, 2178, 3080]
def r11 : List Mask := [641, 776, 2178, 3080]
def r12 : List Mask := [641, 770, 2184, 3074]
def r13 : List Mask := [641, 770, 2184, 3088]
def r14 : List Mask := [641, 776, 2184, 3073]
def r15 : List Mask := [641, 776, 2184, 3074]
def r16 : List Mask := [641, 784, 2184, 3074]
def r17 : List Mask := [641, 1154, 2180, 3073]
def r18 : List Mask := [641, 1154, 2180, 3080]
def r19 : List Mask := [641, 770, 1154, 2180]
def r20 : List Mask := [641, 776, 1154, 2180]
def r21 : List Mask := [641, 1154, 2184, 3073]
def r22 : List Mask := [641, 1154, 2184, 3076]
def r23 : List Mask := [641, 1154, 2184, 3088]
def r24 : List Mask := [641, 770, 1154, 2184]
def r25 : List Mask := [641, 772, 1154, 2184]
def r26 : List Mask := [641, 776, 1154, 2184]
def r27 : List Mask := [641, 784, 1154, 2184]
def r28 : List Mask := [641, 1160, 2192, 3073]
def r29 : List Mask := [641, 1160, 2192, 3074]
def r30 : List Mask := [641, 1160, 2192, 3104]
def r31 : List Mask := [641, 770, 1160, 2192]
def r32 : List Mask := [641, 776, 1160, 2192]
def r33 : List Mask := [641, 800, 1160, 2192]
def r34 : List Mask := [385, 642, 1156, 2184]
def r35 : List Mask := [385, 642, 1160, 2192]
def r36 : List Mask := [385, 648, 1154, 2192]
def localLiteral : List (List Mask) := [r00,r01,r02,r03,r04,r05,r06,r07,r08,r09,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36]
theorem exact_literal : M2424Census.activeLiteral = localLiteral := rfl

def eval25 (B : List Mask) : Bool :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboRun 5 old A 0 (25-5-2-4)

def startEval (B : List Mask) : CutState :=
  let old := seed 5 2 ++ B
  let A := (slotFamily old ALabels FLabels).filter (fun s => !s.1)
  turboInitial 5 old A 0 (25-5-2-4)

theorem startEval_eq (B : List Mask) : turboEval 5 (startEval B) = eval25 B := rfl

deriving instance DecidableEq for CutState
end ShanDenseSemantics.FanoMinus.M2524
