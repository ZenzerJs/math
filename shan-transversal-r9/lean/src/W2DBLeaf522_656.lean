import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_656W : List WKey := [(1,[656]),(1,[522]),(1,[265,273,289,2116]),(1,[8201,8209,8225,1092]),(1,[274,1042,2066,8210,548,4132]),(1,[4114,4130,268,1036,2060,8204]),(1,[290,1058,2082,8226,4108,4116]),(1,[322,1090,2114,4162,8258]),(1,[386,1154,2178,4226,8322,580]),(1,[1154,2178,324,580,4164,8260]),(1,[388,1156,2180,4228,8324]),(1,[392,1160,2184,8328,608,4192]),(1,[4232,336,1104,2128,8272,4256]),(1,[4168,4176,416,1184,2208,8352])]
theorem Leaf522_656Cover : enoughAvoid [193] (656 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 1 Leaf522_656W = true := by decide +kernel
theorem Leaf522_656Cliq : cliques (656 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_656W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_656Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (656 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (656 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_656Cover Leaf522_656Cliq
  change 1*v ≤ 14 at cap
  omega
#print axioms Leaf522_656Cut
end ShanDenseSemantics.D193b
