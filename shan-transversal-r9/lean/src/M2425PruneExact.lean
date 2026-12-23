import M2425ExactPruneBlock0
import M2425ExactPruneBlock1
import M2425ExactPruneBlock2
import M2425ExactPruneBlock3
import M2425ExactPruneBlock4
import M2425ExactPruneBlock5
import M2425ExactPruneBlock6
import M2425ExactPruneBlock7
import M2425ExactPruneBlock8
import M2425ExactPruneBlock9
import M2425ExactPruneBlock10
import M2425ExactPruneBlock11
import M2425ExactPruneBlock12
import M2425ExactPruneBlock13
import M2425ExactPruneBlock14
import M2425ExactPruneBlock15
import M2425ExactPruneBlock16
import M2425ExactPruneBlock17
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem repsDecompExact : reps = exBlock0 ++ exBlock1 ++ exBlock2 ++ exBlock3 ++ exBlock4 ++ exBlock5 ++ exBlock6 ++ exBlock7 ++ exBlock8 ++ exBlock9 ++ exBlock10 ++ exBlock11 ++ exBlock12 ++ exBlock13 ++ exBlock14 ++ exBlock15 ++ exBlock16 ++ exBlock17 := by rfl
def activeLiteral : List (List Mask) := [[641, 770, 1154, 2180, 3080], [641, 776, 1154, 2180, 3073], [641, 776, 1154, 2180, 3080], [641, 770, 1154, 2184, 3088], [641, 772, 1154, 2184, 3076], [641, 772, 1154, 2184, 3088], [641, 776, 1154, 2184, 3073], [641, 776, 1154, 2184, 3076], [641, 784, 1154, 2184, 3073], [641, 784, 1154, 2184, 3076], [641, 784, 1154, 2184, 3088], [641, 770, 1160, 2192, 3074], [641, 770, 1160, 2192, 3104], [641, 776, 1160, 2192, 3073], [641, 776, 1160, 2192, 3074], [641, 800, 1160, 2192, 3073], [641, 800, 1160, 2192, 3074], [641, 800, 1160, 2192, 3104], [385, 642, 1156, 2184, 3073], [385, 642, 1156, 2184, 3088], [385, 642, 772, 1156, 2184], [385, 642, 776, 1156, 2184], [385, 642, 784, 1156, 2184], [385, 642, 1160, 2192, 3073], [385, 642, 1160, 2192, 3076], [385, 642, 1160, 2192, 3104], [385, 648, 1154, 2192, 3073], [385, 648, 1154, 2192, 3076]]
theorem activeExact : active = activeLiteral := by
  simp only [active,activeLiteral,repsDecompExact,List.filter_append,exact0,exact1,exact2,exact3,exact4,exact5,exact6,exact7,exact8,exact9,exact10,exact11,exact12,exact13,exact14,exact15,exact16,exact17]
  rfl
#print axioms activeExact
end ShanDenseSemantics.FanoMinus.M2425Census
