import PaschBlock

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem block_congr_tail (g : Mask → Bool) (k : Bool) (o : List Mask) (L R : List Slot) (ih : ∀ old, maxBlock g L old = maxBlock g R old) (old : List Mask) : maxBlock g ((k,o)::L) old = maxBlock g ((k,o)::R) old := by simp only [maxBlock, ih]
def completeStock25 : List Slot := []
def completeStock24 : List Slot := (false, [448,704,1216,2240,4288,8384]) :: completeStock25
def completeStock23 : List Slot := (false, [416,672,1184,2208,4256,8352]) :: completeStock24
def completeStock22 : List Slot := (false, [352,608,1120,2144,4192,8288]) :: completeStock23
def completeStock21 : List Slot := (false, [400,656,1168,2192,4240,8336]) :: completeStock22
def completeStock20 : List Slot := (false, [336,592,1104,2128,4176,8272]) :: completeStock21
def completeStock19 : List Slot := (false, [392,648,1160,2184,4232,8328]) :: completeStock20
def completeStock18 : List Slot := (false, [328,584,1096,2120,4168,8264]) :: completeStock19
def completeStock17 : List Slot := (false, [388,644,1156,2180,4228,8324]) :: completeStock18
def completeStock16 : List Slot := (false, [324,580,1092,2116,4164,8260]) :: completeStock17
def completeStock15 : List Slot := (false, [292,548,1060,2084,4132,8228]) :: completeStock16
def completeStock14 : List Slot := (false, [276,532,1044,2068,4116,8212]) :: completeStock15
def completeStock13 : List Slot := (false, [268,524,1036,2060,4108,8204]) :: completeStock14
def completeStock12 : List Slot := (false, [386,642,1154,2178,4226,8322]) :: completeStock13
def completeStock11 : List Slot := (false, [322,578,1090,2114,4162,8258]) :: completeStock12
def completeStock10 : List Slot := (false, [290,546,1058,2082,4130,8226]) :: completeStock11
def completeStock9 : List Slot := (false, [274,530,1042,2066,4114,8210]) :: completeStock10
def completeStock8 : List Slot := (false, [266,522,1034,2058,4106,8202]) :: completeStock9
def completeStock7 : List Slot := (false, [385,641,1153,2177,4225,8321]) :: completeStock8
def completeStock6 : List Slot := (false, [321,577,1089,2113,4161,8257]) :: completeStock7
def completeStock5 : List Slot := (false, [289,545,1057,2081,4129,8225]) :: completeStock6
def completeStock4 : List Slot := (false, [273,529,1041,2065,4113,8209]) :: completeStock5
def completeStock3 : List Slot := (false, [265,521,1033,2057,4105,8201]) :: completeStock4
def completeStock2 : List Slot := (true, [3073,3074,3076,3080,3088,3104,3136,3200]) :: completeStock3
def completeStock1 : List Slot := (true, [4609,4610,4612,4616,4624,4640,4672,4736]) :: completeStock2
def completeStock0 : List Slot := (true, [8449,8450,8452,8456,8464,8480,8512,8576]) :: completeStock1
theorem identifyStock : paschSlots [] = completeStock0 := by decide +kernel
theorem identifySeed : paschPartialSeed [] = [7,56,1792,6400,10752,13312] := by decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
