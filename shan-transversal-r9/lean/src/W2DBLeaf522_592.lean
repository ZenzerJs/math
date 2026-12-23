import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_592W : List WKey := [(2,[592]),(2,[522]),(2,[265,273,289,2180]),(2,[8201,8209,8225,1156]),(2,[274,1042,2066,8210,548,4132]),(2,[4114,4130,268,1036,2060,8204]),(2,[290,1058,2082,8226,4108,4116]),(1,[4130,4162,388,8324,4192]),(1,[322,1090,2114,4162,8258,644]),(2,[386,1154,2178,4226,8322]),(2,[324,1092,2116,4164,8260]),(1,[290,322,2180,4228,8324,352]),(1,[1090,2114,8258,388,644,4228]),(2,[328,1096,2120,8264,672,4256]),(2,[4168,400,1168,2192,8336,4192]),(2,[4232,4240,352,1120,2144,8288])]
theorem Leaf522_592Cover : enoughAvoid [193] (592 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 2 Leaf522_592W = true := by decide +kernel
theorem Leaf522_592Cliq : cliques (592 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_592W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_592Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (592 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (592 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_592Cover Leaf522_592Cliq
  change 2*v ≤ 28 at cap
  omega
#print axioms Leaf522_592Cut
end ShanDenseSemantics.D193b
