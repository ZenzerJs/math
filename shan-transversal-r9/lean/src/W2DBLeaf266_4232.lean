import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf266_4232W : List WKey := [(2,[4232]),(2,[266]),(2,[8201,8209,8225]),(2,[273,289,1090,1092]),(1,[530,1042,2066,4114,8210,292]),(1,[530,1042,2066,4114,292,8228]),(1,[8210,8226,8322,324,580,2116]),(1,[546,1058,2082,4130,8226,276]),(1,[546,1058,2082,4130,276,8212]),(1,[578,2114,8212,8228,8324]),(1,[578,2180,8324,592,608]),(1,[2114,4162,8258,388,644,1156]),(1,[4162,8258,388,644,1156,2180]),(1,[642,1154,2178,8322,324,4164]),(2,[524,1036,2060,8204]),(1,[1154,2178,324,580,4164,8260]),(1,[642,2116,4164,8260,656,672]),(2,[584,1096,2120,8264]),(1,[592,4176,416,1184,2208,8352]),(1,[4176,416,672,1184,2208,8352]),(1,[400,656,1168,2192,8336,4192]),(1,[400,1168,2192,8336,608,4192])]
theorem Leaf266_4232Cover : enoughAvoid [193] (4232 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) [] 2 Leaf266_4232W = true := by decide +kernel
theorem Leaf266_4232Cliq : cliques (4232 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf266_4232W.map Prod.snd) = true := by decide +kernel
theorem Leaf266_4232Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (4232 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (4232 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf266_4232Cover Leaf266_4232Cliq
  change 2*v ≤ 28 at cap
  omega
#print axioms Leaf266_4232Cut
end ShanDenseSemantics.D193b
