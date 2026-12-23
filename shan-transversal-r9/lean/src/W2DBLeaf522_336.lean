import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf522_336W : List WKey := [(10,[336]),(10,[522]),(8,[265,8201]),(3,[265,289]),(2,[8201,8209,8225]),(1,[8201,8204,8264,8328]),(9,[8209,8225,1092,1156]),(1,[289,2192]),(7,[289,2116,416]),(1,[8225,1156,1168,8288]),(1,[1042,2066,4114,268,8204]),(3,[1042,2066,8210,4108]),(7,[1042,2066,8210,548]),(10,[4114,4130,268,1036,2060,8204]),(1,[8210,8226,8322,1036,2060,4108]),(10,[290,1058,2082,8226,532,4116]),(1,[2082,4130,8226,1036,1156]),(10,[1090,2114,4162,8258,388,644]),(5,[386,1154,2178,4226,580,8260]),(2,[386,2178,4226,580,1092,8260]),(4,[386,2116,4164,8260,416]),(6,[1154,8322,4108,4164]),(4,[2178,4226,8322,548,580]),(1,[4108,4164,4168]),(10,[1096,2120,4168,8336]),(1,[1096,2120,656,4240,8336]),(10,[8264,656,1168,2192,4240,8288]),(10,[392,8328,608,1120,2144,4192])]
theorem Leaf522_336Cover : enoughAvoid [193] (336 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) [] 10 Leaf522_336W = true := by decide +kernel
theorem Leaf522_336Cliq : cliques (336 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf522_336W.map Prod.snd) = true := by decide +kernel
theorem Leaf522_336Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (336 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (336 :: 522 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf522_336Cover Leaf522_336Cliq
  change 10*v ≤ 148 at cap
  omega
#print axioms Leaf522_336Cut
end ShanDenseSemantics.D193b
