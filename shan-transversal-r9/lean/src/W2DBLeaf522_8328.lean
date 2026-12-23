import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_8328W : List WKey := [(1,[8328]),(1,[522]),(1,[265,273,289]),(1,[8209,8225,1092,1156]),(1,[274,1042,2066,4114,8210,548]),(1,[290,1058,2082,4130,8226,532]),(1,[1090,4162,8258,388,644,2180]),(1,[322,2114,4116,4132,4228]),(1,[386,2116,4164,8260,400,416]),(1,[268,1036,2060,4108]),(1,[1154,2178,4226,324,580,8260]),(1,[328,1096,2120,4168]),(1,[336,8272,672,1184,2208,4256]),(1,[656,1168,2192,4240,352,8288])]
theorem Leaf522_8328Cover : enoughAvoid [193] (8328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 1 Leaf522_8328W = true := by decide +kernel
theorem Leaf522_8328Cliq : cliques (8328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_8328W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_8328Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (8328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (8328 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_8328Cover Leaf522_8328Cliq
  change 1*v ≤ 14 at cap
  omega
#print axioms Leaf522_8328Cut
end ShanDenseSemantics.D193b
