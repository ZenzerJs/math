import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def Leaf266_2128W : List WKey := [(10,[2128]),(10,[266]),(8,[273,8209]),(3,[273,289]),(2,[8201,8209,8225]),(1,[8209,8210,8212,8336]),(1,[289,524]),(7,[289,642,292]),(9,[8201,8225,4226,4228]),(1,[8225,8226,4108,4228]),(10,[8210,8226,524,1036,2060,4108]),(10,[578,1090,4162,8258,388,2180]),(4,[642,1154,8322,292,324]),(2,[2178,4226,8322,324,580,1092]),(5,[2178,8322,324,580,1092,4164]),(4,[2178,580,1092,8260,2208]),(10,[530,1042,4114,8204]),(1,[530,4114,1036,2060,8204]),(10,[546,1058,2082,4130,276,8212]),(6,[1154,4164,8260,1168]),(1,[2180,4228,608,1120,8288]),(1,[584,1096,4168,400,8336]),(3,[584,4168,8264,1168]),(7,[584,4168,8264,2208]),(10,[1096,400,656,4240,8336,1120]),(10,[1160,2184,352,608,4192,8288]),(1,[8260,8264,656,1168,4240,8288]),(1,[1042,1154,1168])]
theorem Leaf266_2128Cover : enoughAvoid [193] (2128 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) [] 10 Leaf266_2128W = true := by decide +kernel
theorem Leaf266_2128Cliq : cliques (2128 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) (Leaf266_2128W.map Prod.snd) = true := by decide +kernel
theorem Leaf266_2128Cut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : (2128 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : (2128 :: 266 :: (paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb Leaf266_2128Cover Leaf266_2128Cliq
  change 10*v ≤ 148 at cap
  omega
#print axioms Leaf266_2128Cut
end ShanDenseSemantics.D193b
