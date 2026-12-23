import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf266_8264W : List WKey := [(2,[8264]),(2,[266]),(1,[273,289]),(1,[273,276,336,400]),(2,[8209,8225]),(1,[289,292,352,416]),(2,[8210,8226,524,1036,2060,4108]),(2,[642,1154,2178,4226,276,292,324]),(2,[8322,580,1092,2116,4164,8336,8352]),(1,[546,1058,2082,4130,276,8212]),(1,[8212,8324,8336,608,1120,2144,4192]),(2,[8228,8324,592,1104,2128,4176,8352]),(1,[530,1042,2066,4114,292,388,416]),(1,[530,546,578,388,1156,4228]),(1,[2066,2082,2114,388,1156,4228]),(1,[578,1090,2114,4162,388,8324]),(1,[4114,4130,4162,388,644,2180]),(1,[1042,1058,1090,388,644,2180]),(2,[648,1160,2184,4232,336,352]),(1,[400,8336,608,1120,2144,4192])]
theorem Leaf266_8264Cover : enoughAvoid [193] (8264 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) [] 2 Leaf266_8264W = true := by decide +kernel
theorem Leaf266_8264Cliq : cliques (8264 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf266_8264W.map Prod.snd) = true := by decide +kernel
theorem Leaf266_8264Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (8264 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (8264 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf266_8264Cover Leaf266_8264Cliq
  change 2*v ≤ 28 at cap
  omega
#print axioms Leaf266_8264Cut
end ShanDenseSemantics.D193b
