import W2V15BTools
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def x274_20 : WTree := .cap 1 [(1,[529,4113,8209]),(1,[289,545,4129,8225]),(1,[1034,2058,532,4116,8212]),(1,[8202,8226,532,1044,2068,4116]),(1,[274]),(1,[546,1058,2082,4130,268,8204]),(1,[1154,4164,1160,1184]),(1,[2178,580,2184,2208]),(1,[642,4226,8322,324,1092,2116]),(1,[388,644,1156,2180,4228]),(1,[392,8328,608,1120,2144,4192]),(1,[592,1104,2128,4176,8272,416]),(1,[656,1168,2192,4240,8336,352]),(1,[328,1096,2120,8264,672,4256])]
theorem x274_20ok : check [193] 15 x274_20 (274::pre) [8201,265,292,8258,4162,2114,1090,578] = true := by decide +kernel
end ShanDenseSemantics.Pasch4616Cap15
