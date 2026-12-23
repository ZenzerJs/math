import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_4168W : List WKey := [(1,[4168]),(1,[522]),(1,[265,273,289]),(1,[8201,8209,8225]),(1,[274,1042,2066,8210,548,4132]),(1,[4114,4130,268,1036,2060,8204]),(1,[290,1058,2082,8226,532,4116]),(1,[322,8258,644,1156,2180,4228]),(1,[386,1154,2178,4226,8322,580]),(1,[4226,324,580,1092,2116,8260]),(1,[1090,2114,388,644,4228,8324]),(1,[392,1160,2184,8328,592,608]),(1,[336,1104,2128,8272,672,4256]),(1,[656,4240,352,1120,2144,8288])]
theorem Leaf522_4168Cover : enoughAvoid [193] (4168 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 1 Leaf522_4168W = true := by decide +kernel
theorem Leaf522_4168Cliq : cliques (4168 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_4168W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_4168Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (4168 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (4168 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_4168Cover Leaf522_4168Cliq
  change 1*v ≤ 14 at cap
  omega
#print axioms Leaf522_4168Cut
end ShanDenseSemantics.D193b
