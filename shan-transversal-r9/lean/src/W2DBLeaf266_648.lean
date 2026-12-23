import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf266_648W : List WKey := [(1,[648]),(1,[266]),(1,[8201,8209,8225]),(1,[273,289,2114,2116]),(1,[530,1042,2066,4114,292,8228]),(1,[8210,8226,8322,324,1092,4164]),(1,[546,1058,2082,4130,276,8212]),(1,[578,1090,8258,388,2180,4228]),(1,[4162,1156,8324,4176,4192]),(1,[1036,2060,4108,8204]),(1,[1154,2178,4226,324,580,8260]),(1,[1096,2120,4168,8264]),(1,[592,416,1184,2208,4256,8352]),(1,[400,1168,2192,4240,8336,608])]
theorem Leaf266_648Cover : enoughAvoid [193] (648 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) [] 1 Leaf266_648W = true := by decide +kernel
theorem Leaf266_648Cliq : cliques (648 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf266_648W.map Prod.snd) = true := by decide +kernel
theorem Leaf266_648Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (648 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (648 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf266_648Cover Leaf266_648Cliq
  change 1*v ≤ 14 at cap
  omega
#print axioms Leaf266_648Cut
end ShanDenseSemantics.D193b
