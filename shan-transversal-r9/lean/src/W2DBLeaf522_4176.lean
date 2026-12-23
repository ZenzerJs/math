import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_4176W : List WKey := [(2,[4176]),(2,[522]),(2,[265,8201]),(2,[273,289,2116,2180]),(2,[8209,8225,1092,1156]),(1,[274,1042,2066,8210,4108,4132]),(1,[274,1042,2066,8210,548,4132]),(1,[290,1058,2082,8226,532]),(1,[290,4130,8226,1036,2060]),(2,[322,1090,2114,8258,644,4228]),(2,[386,1154,2178,4226,8322,580]),(2,[4226,324,8260,4256]),(1,[1058,2082,4130,268,8204]),(1,[268,1036,2060,4108,8204]),(1,[532,548,580,644]),(2,[328,1096,2120,8264,656,672]),(2,[4232,352,1120,2144,8288]),(2,[400,1168,2192,8336,608])]
theorem Leaf522_4176Cover : enoughAvoid [193] (4176 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 2 Leaf522_4176W = true := by decide +kernel
theorem Leaf522_4176Cliq : cliques (4176 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_4176W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_4176Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (4176 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (4176 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_4176Cover Leaf522_4176Cliq
  change 2*v ≤ 29 at cap
  omega
#print axioms Leaf522_4176Cut
end ShanDenseSemantics.D193b
