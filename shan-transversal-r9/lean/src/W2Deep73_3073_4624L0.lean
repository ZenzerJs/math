import WeightedAvoid
namespace ShanDenseSemantics.W2Deep73_3073_4624
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace L0
private def base := [3073,4624] ++ paschPartialSeed [73]
private def w : List WKey := [(2, [273, 8209]), (4, [273, 274, 276, 336, 400]), (4, [8209, 8210, 8212, 8272, 8336]), (6, [289, 545, 4129, 8225]), (6, [385, 641, 4225, 8321, 1092, 2116]), (6, [266, 522, 1034, 2058, 4106, 8202]), (6, [1042, 2066, 292, 548, 4132, 8228]), (2, [8210, 8212, 8272, 672, 1184, 2208, 4256]), (3, [290, 546, 4130, 8226, 2068, 2180, 2192]), (3, [290, 546, 4130, 8226, 1044, 1156, 1168]), (1, [1058, 1060, 400, 8336, 1120]), (2, [1058, 1060, 1120, 1184]), (3, [1058, 2082, 388, 644, 4228, 8324]), (1, [2082, 2084, 400, 8336, 2144]), (2, [2082, 2084, 2144, 2208]), (3, [386, 642, 4226, 8322, 1044, 2068]), (3, [386, 642, 4226, 8322, 1060, 2084]), (6, [268, 524, 1036, 2060, 4108, 8204]), (2, [274, 276, 336, 672, 1184, 2208, 4256]), (6, [1154, 2178, 324, 580, 4164, 8260]), (3, [388, 644, 1156, 2180, 4228, 8324]), (6, [1104, 2128, 416, 672, 4256, 8352]), (3, [1168, 2192, 352, 608, 4192, 8288]), (3, [352, 608, 1120, 2144, 4192, 8288])]
private theorem en : enoughAvoid [73] (base) [392, 648, 1160, 2184, 4232, 8328, 322, 578, 1090, 2114, 4162, 8258] 6 w = true := by decide +kernel
private theorem cl : cliques (base) (w.map Prod.snd) = true := by decide +kernel
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (base) ⊆ H) (hb : ∀ t ∈ ([392, 648, 1160, 2184, 4232, 8328, 322, 578, 1090, 2114, 4162, 8258] : List Mask), t ∉ H) : v ≤ 14 := by
  have q := physical_weighted_avoid_cap h (by decide +kernel) hs hb en cl
  change 6*v ≤ 86 at q
  omega
#print axioms cap
end L0
end ShanDenseSemantics.W2Deep73_3073_4624
