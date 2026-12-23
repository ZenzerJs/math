import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_4240W : List WKey := [(2,[4240]),(2,[522]),(1,[265,273,289]),(1,[265,289,1090,1092]),(1,[8201,8209,8225]),(1,[8201,8225,2114,2116]),(1,[273,289,2116,2180]),(1,[8209,8225,1092,1156]),(1,[274,1042,2066,8210,4108,4132]),(1,[274,1042,2066,8210,548,4132]),(2,[290,1058,2082,8226,532]),(1,[322,1090,2114,4162,8258,644]),(1,[4130,4162,4192]),(1,[4162,388,644,1156,2180,8324]),(1,[4162,388,8324,4192]),(1,[322,8258,548,644]),(2,[386,1154,2178,8322,580,4164]),(1,[4130,268,1036,2060,8204]),(1,[268,1036,2060,4108,8204]),(2,[4168,416,1184,2208,8352]),(2,[392,1160,2184,8328,592,608]),(2,[336,1104,2128,8272,672])]
theorem Leaf522_4240Cover : enoughAvoid [193] (4240 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 2 Leaf522_4240W = true := by decide +kernel
theorem Leaf522_4240Cliq : cliques (4240 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_4240W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_4240Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (4240 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (4240 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_4240Cover Leaf522_4240Cliq
  change 2*v ≤ 29 at cap
  omega
#print axioms Leaf522_4240Cut
end ShanDenseSemantics.D193b
