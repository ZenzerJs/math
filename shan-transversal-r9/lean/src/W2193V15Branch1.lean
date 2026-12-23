import WeightedAvoid
namespace ShanDenseSemantics.PaschW2D193V15
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace B1
private def old := [3080,4624] ++ paschPartialSeed [193]
private def W : List WKey := [(2, [265, 521, 4105, 8201]), (1, [273, 1041, 2065, 8209]), (1, [1041, 1042, 1044, 1104, 1168]), (1, [2065, 2066, 2068, 2128, 2192]), (2, [289, 545, 1057, 2081, 4129, 8225]), (1, [4106, 4130, 276, 1044, 2068, 8212]), (1, [266, 4106, 8202, 1060, 2084]), (1, [1058, 2082, 4130, 268, 8204]), (1, [1058, 2082, 268, 524, 4108, 8204]), (2, [578]), (2, [386, 1154, 8322, 324, 1092, 8260, 644]), (1, [386, 2178, 4226, 8322, 324, 2116, 8260]), (1, [386, 2178, 8322, 324, 2116, 4164, 8260]), (1, [4226, 4228, 4232, 4256]), (1, [274, 1042, 2066, 8210, 524, 548]), (1, [273, 274, 276, 336, 400]), (1, [8209, 8210, 8212, 8272, 8336]), (1, [266, 8202, 548, 1060, 2084, 4132]), (1, [4108, 4132, 4164, 4228]), (1, [328, 4168, 8264, 1184, 2208]), (1, [328, 8264, 672, 1184, 2208, 4256]), (1, [4168, 400, 1168, 2192, 8336, 4192]), (1, [392, 648, 4232, 8328, 1120, 2144]), (1, [392, 8328, 1120, 2144, 4192]), (1, [648, 336, 1104, 2128, 8272, 672])]
private theorem c : enoughAvoid [193] (578::old) [] 2 W = true := by decide +kernel
private theorem e : cliques (578::old) (W.map Prod.snd) = true := by decide +kernel
theorem cap {H E : List Mask} {m v : Nat} (h : BBPhysical m 3 2 v H [193] E)
    (hs : (578::old) ⊆ H) (hb : ∀ t ∈ ([] : List Mask), t ∉ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs hb c e
  change 2*v ≤ 29 at z
  omega
#print axioms cap
end B1
end ShanDenseSemantics.PaschW2D193V15
