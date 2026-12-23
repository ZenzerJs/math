import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_328W : List WKey := [(1,[328]),(1,[522]),(1,[8201,8209,8225]),(1,[273,289,2116,2180]),(1,[274,1042,2066,4114,8210,548]),(1,[290,1058,2082,4130,8226,532]),(1,[8258,388,1156,4228,8272,8288]),(1,[386,2178,4226,580,1092,8260]),(1,[1154,8322,4116,4132,4164]),(1,[1036,2060,4108,8204]),(1,[1090,2114,4162,388,644,8324]),(1,[1160,2184,4232,8328]),(1,[592,1104,2128,4176,416,8352]),(1,[400,8336,608,1120,2144,4192])]
theorem Leaf522_328Cover : enoughAvoid [193] (328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 1 Leaf522_328W = true := by decide +kernel
theorem Leaf522_328Cliq : cliques (328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_328W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_328Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_328Cover Leaf522_328Cliq
  change 1*v ≤ 14 at cap
  omega
#print axioms Leaf522_328Cut
end ShanDenseSemantics.D193b
