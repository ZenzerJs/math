import WeightedAvoid
namespace ShanDenseSemantics.W2Deep73_3073_4624
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L4
private def base := [3073,4624] ++ paschPartialSeed [73]
private def w : List WKey := [(15, [273, 8209]), (10, [273, 274, 276, 336, 400]), (10, [8209, 8210, 8212, 8272, 8336]), (24, [289, 545, 4129, 8225]), (24, [266, 522, 1034, 4106, 8202]), (5, [274, 8210, 1060, 1156, 1184]), (10, [274, 276, 336, 672, 1184, 2208, 4256]), (10, [8210, 8212, 8272, 672, 1184, 2208, 4256]), (5, [290, 546, 1058, 4130, 8226, 2180]), (20, [290, 546, 4130, 8226, 1156, 2180]), (5, [1058, 1154, 276, 8212, 1184]), (15, [1058, 1060, 400, 8336, 1120]), (24, [2114]), (5, [386, 642, 4226, 8322, 1044, 2068]), (20, [386, 642, 4226, 8322, 2068, 2084]), (10, [1042, 1154, 292, 548, 4132, 8228, 1168]), (10, [1154, 324, 580, 4164, 8260]), (24, [268, 524, 1036, 2060, 4108, 8204]), (5, [292, 548, 1060, 2084, 4132, 8228]), (10, [292, 548, 4132, 8228, 1168, 2192]), (15, [324, 580, 1092, 4164, 8260]), (5, [336, 8272, 672, 1184, 2208, 4256]), (15, [1168, 2192, 352, 608, 4192, 8288]), (10, [352, 608, 1120, 4192, 8288]), (15, [1042, 1044, 1104, 416, 672, 4256, 8352]), (10, [1044, 1092, 1104, 416, 8352])]
private theorem en : enoughAvoid [73] (2114::base) [392, 648, 1160, 2184, 4232, 8328] 24 w = true := by decide +kernel
private theorem cl : cliques (2114::base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (2114::base) ⊆ H) (hb : ∀ t ∈ ([392, 648, 1160, 2184, 4232, 8328] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 24*v ≤ 331 at q
  omega
#print axioms cap
end L4
end ShanDenseSemantics.W2Deep73_3073_4624
