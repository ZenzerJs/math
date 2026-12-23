import M2424ExactPruneBlock0
import M2424ExactPruneBlock1
import M2424ExactPruneBlock2
import M2424ExactPruneBlock3
import M2424ExactPruneBlock4
import M2424ExactPruneBlock5
import M2424ExactPruneBlock6
import M2424ExactPruneBlock7
import M2424ExactPruneBlock8
import M2424ExactPruneBlock9
import M2424ExactPruneBlock10
import M2424ExactPruneBlock11
import M2424ExactPruneBlock12
import M2424ExactPruneBlock13
import M2424ExactPruneBlock14
import M2424ExactPruneBlock15
import M2424ExactPruneBlock16
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem repsDecompExact : reps = exBlock0 ++ exBlock1 ++ exBlock2 ++ exBlock3 ++ exBlock4 ++ exBlock5 ++ exBlock6 ++ exBlock7 ++ exBlock8 ++ exBlock9 ++ exBlock10 ++ exBlock11 ++ exBlock12 ++ exBlock13 ++ exBlock14 ++ exBlock15 ++ exBlock16 := by rfl
def activeLiteral : List (List Mask) := [[769, 1153, 2178, 3080], [772, 1153, 2178, 3076], [772, 1153, 2178, 3080], [776, 1153, 2178, 3076], [776, 1153, 2178, 3080], [769, 1153, 2184, 3088], [770, 1153, 2184, 3074], [770, 1153, 2184, 3088], [641, 770, 2178, 3080], [641, 772, 2178, 3076], [641, 772, 2178, 3080], [641, 776, 2178, 3080], [641, 770, 2184, 3074], [641, 770, 2184, 3088], [641, 776, 2184, 3073], [641, 776, 2184, 3074], [641, 784, 2184, 3074], [641, 1154, 2180, 3073], [641, 1154, 2180, 3080], [641, 770, 1154, 2180], [641, 776, 1154, 2180], [641, 1154, 2184, 3073], [641, 1154, 2184, 3076], [641, 1154, 2184, 3088], [641, 770, 1154, 2184], [641, 772, 1154, 2184], [641, 776, 1154, 2184], [641, 784, 1154, 2184], [641, 1160, 2192, 3073], [641, 1160, 2192, 3074], [641, 1160, 2192, 3104], [641, 770, 1160, 2192], [641, 776, 1160, 2192], [641, 800, 1160, 2192], [385, 642, 1156, 2184], [385, 642, 1160, 2192], [385, 648, 1154, 2192]]
theorem activeExact : active = activeLiteral := by
  simp only [active,activeLiteral,repsDecompExact,List.filter_append,exact0,exact1,exact2,exact3,exact4,exact5,exact6,exact7,exact8,exact9,exact10,exact11,exact12,exact13,exact14,exact15,exact16]
  rfl
#print axioms activeExact
end ShanDenseSemantics.FanoMinus.M2424Census
