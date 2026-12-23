import W1BCert
namespace ShanDenseSemantics.W1D193B
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 30000
set_option maxHeartbeats 0
private def p0 : WTree := .cap 1 [(1,[521, 4105]),(1,[273, 529, 1041, 2065, 4113, 8209]),(1,[289, 545, 1057, 2081, 4129, 8225]),(1,[266]),(1,[530, 1042, 2066, 4114, 292, 8228]),(1,[8210, 8226, 524, 4108]),(1,[546, 1058, 2082, 4130, 276, 8212]),(1,[578, 4162, 388, 1156, 2180, 8324]),(1,[642, 1154, 2178, 4226, 8322]),(1,[324, 580, 1092, 2116, 4164]),(1,[1090, 2114, 388, 644, 4228, 8324]),(1,[8264]),(1,[648, 4232, 336, 352]),(1,[592, 1104, 2128, 4176, 416, 8352]),(1,[400, 8336, 608, 1120, 2144, 4192])]
private theorem p0v : validates p0 (266::8264::oldB) [] = true := by decide +kernel
theorem exclude266_8264 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hf : fB ⊆ H) (ha : 266 ∈ H) (hb : 8264 ∈ H) : False := pairFails h hf ha hb (by decide +kernel) p0v
#print axioms exclude266_8264
end ShanDenseSemantics.W1D193B
