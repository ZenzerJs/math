import WeightedAvoid
namespace ShanDenseSemantics.D193b
open ShanDenseSearch PaschSplitCut
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def TopW : List WKey := [(2,[8201,8209,8225]),(2,[265,273,289]),(2,[578,1090,388,2180,4228,8324]),(2,[322,2114,4162,8258,644,1156]),(1,[386,642,1154,2116,4164,8260]),(1,[386,1154,2178,4226,580,8260]),(1,[386,2178,8322,580,1092,4164]),(1,[386,4226,8322,580,1092,2116]),(2,[642,2178,4226,8322,324,1092]),(1,[1154,324,580,2116,4164,8260]),(2,[328,584,1096,2120,4168,8264]),(2,[648,1160,2184,4232,336,8272]),(2,[392,8328,592,1104,2128,4176]),(2,[400,1168,2192,8336,608,4192]),(2,[656,4240,352,1120,2144,8288]),(2,[416,672,1184,2208,4256,8352])]
theorem TopCover : enoughAvoid [193] ((paschPartialSeed [193] ++ [3073,4609])) [266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210,290,546,1058,2082,4130,8226,268,524,1036,2060,4108,8204,276,532,1044,2068,4116,8212,292,548,1060,2084,4132,8228] 2 TopW = true := by decide +kernel
theorem TopCliq : cliques ((paschPartialSeed [193] ++ [3073,4609])) (TopW.map Prod.snd) = true := by decide +kernel
theorem TopCut {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E) (hv : 15 ≤ v)
  (hs : ((paschPartialSeed [193] ++ [3073,4609])) ⊆ H) (hb : ∀ t ∈ ([266,522,1034,2058,4106,8202,274,530,1042,2066,4114,8210,290,546,1058,2082,4130,8226,268,524,1036,2060,4108,8204,276,532,1044,2068,4116,8212,292,548,1060,2084,4132,8228] : List Nat), t ∉ H) : False := by
  have cap := physical_weighted_avoid_cap h (by decide +kernel : ((paschPartialSeed [193] ++ [3073,4609])).Nodup) hs hb TopCover TopCliq
  change 2*v ≤ 27 at cap
  omega
#print axioms TopCut
end ShanDenseSemantics.D193b
