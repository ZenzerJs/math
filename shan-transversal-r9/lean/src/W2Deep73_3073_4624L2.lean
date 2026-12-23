import WeightedAvoid
namespace ShanDenseSemantics.W2Deep73_3073_4624
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L2
private def base := [3073,4624] ++ paschPartialSeed [73]
private def w : List WKey := [(1, [273, 274, 276, 336, 2208]), (1, [273, 274, 2084, 2208]), (1, [8209, 8210, 8212, 8272, 1184]), (1, [8209, 8210, 1060, 1184]), (2, [289, 545, 4129, 8225]), (2, [641, 4225, 324, 1092, 2116, 8260]), (2, [266, 1034, 2058, 4106, 8202]), (2, [290, 1058, 2082, 8226, 644]), (2, [578]), (2, [386, 1154, 2178, 8322, 4132, 4164]), (2, [268, 524, 1036, 2060, 4108, 8204]), (1, [1042, 2066, 292, 548, 4132, 8228]), (1, [4226, 292, 1060, 2084, 8228]), (1, [548, 4132, 400, 1168, 2192, 8336]), (1, [4130, 4132, 400, 1168, 2192, 8336, 4192]), (2, [352, 1120, 2144, 4192, 8288]), (1, [4130, 4226, 276, 1044, 2068, 8212, 4256]), (1, [336, 1104, 2128, 8272, 672, 4256]), (1, [1042, 1044, 1104, 416, 672, 4256, 8352]), (1, [2066, 2068, 2128, 416, 672, 4256, 8352])]
private theorem en : enoughAvoid [73] (578::base) [392, 648, 1160, 2184, 4232, 8328] 2 w = true := by decide +kernel
private theorem cl : cliques (578::base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (578::base) ⊆ H) (hb : ∀ t ∈ ([392, 648, 1160, 2184, 4232, 8328] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 2*v ≤ 28 at q
  omega
#print axioms cap
end L2
end ShanDenseSemantics.W2Deep73_3073_4624
