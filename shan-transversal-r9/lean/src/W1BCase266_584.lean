import W1BCert
namespace ShanDenseSemantics.W1D193B
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 30000
set_option maxHeartbeats 0
private def p0 : WTree := .cap 2 [(2,[4105, 4108, 4232]),(2,[8201, 8204, 8328]),(2,[273, 529, 1041, 2065, 4113, 8209]),(1,[273, 289, 2178, 2180]),(2,[289, 545, 1057, 2081, 4129, 8225]),(2,[266]),(1,[530, 1042, 2066, 4114, 8210, 292]),(1,[530, 1042, 2066, 4114, 292, 8228]),(1,[8210, 8226, 8258, 8322]),(1,[546, 1058, 2082, 4130, 8226, 276]),(1,[546, 1058, 2082, 4130, 276, 8212]),(1,[4162, 4164, 4176, 4192]),(1,[4162, 8258, 1156, 2180]),(1,[4162, 1156, 4176, 4192]),(1,[642, 4226, 8322, 1092, 2116]),(1,[642, 4226, 324, 1092, 2116, 8260]),(1,[1154, 8212, 8228, 8260]),(1,[1154, 2178, 324, 4164, 8260]),(2,[1090, 2114, 388, 644, 4228, 8324]),(2,[584]),(2,[336, 1104, 2128, 8272, 672, 4256]),(2,[656, 4240, 352, 1120, 2144, 8288])]
private theorem p0v : validates p0 (266::584::oldB) [] = true := by decide +kernel
theorem exclude266_584 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [193] E) (hf : fB ⊆ H) (ha : 266 ∈ H) (hb : 584 ∈ H) : False := pairFails h hf ha hb (by decide +kernel) p0v
#print axioms exclude266_584
end ShanDenseSemantics.W1D193B
