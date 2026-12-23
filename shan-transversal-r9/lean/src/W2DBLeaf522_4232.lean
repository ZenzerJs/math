import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_4232W : List WKey := [(1,[4232]),(1,[522]),(1,[265,273,289]),(1,[8201,8209,8225]),(1,[274,1042,2066,8210,548,4132]),(1,[4114,4130,268,1036,2060,8204]),(1,[290,1058,2082,8226,532,4116]),(1,[322,1090,2114,4162,8258,644]),(1,[4162,388,644,1156,2180,8324]),(1,[386,1154,2178,8322,580,4164]),(1,[324,580,1092,2116,4164,8260]),(1,[328,1096,2120,8264,656,672]),(1,[592,4176,416,1184,2208,8352]),(1,[400,1168,2192,8336,608,4192])]
theorem Leaf522_4232Cover : enoughAvoid [193] (4232 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 1 Leaf522_4232W = true := by decide +kernel
theorem Leaf522_4232Cliq : cliques (4232 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_4232W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_4232Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (4232 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (4232 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_4232Cover Leaf522_4232Cliq
  change 1*v ≤ 14 at cap
  omega
#print axioms Leaf522_4232Cut
end ShanDenseSemantics.D193b
