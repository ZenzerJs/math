import W273Main
namespace ShanDenseSemantics.PaschW273Cert15
open ShanDenseSearch PaschDegreeCut PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def ws_92 : List WKey := [(1,[273, 529, 4113]),(1,[289, 545, 4129]),(1,[8321]),(1,[266, 1034, 2058]),(1,[8210]),(1,[290, 322, 386, 1044, 2068]),(1,[290, 546, 4130, 1168, 2192]),(1,[386, 642, 1154, 2178, 4226, 8228, 8260]),(1,[268, 1036, 2060, 8204]),(1,[1058, 2082, 276, 532, 4116]),(1,[392, 1160, 2184, 608, 4192]),(1,[336, 592, 1104, 2128, 4176]),(1,[400, 656, 4240, 1120, 2144, 8288])]
private theorem en_92 : enoughAvoid [73] (8210::8321::o) [] 1 ws_92 = true := by decide +kernel
private theorem cl_92 : cliques (8210::8321::o) (ws_92.map Prod.snd) = true := by decide +kernel
theorem cap_92 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (8210::8321::o) ⊆ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs (ban:=[]) (by simp) en_92 cl_92
  change 1*v ≤ 13 at z
  omega

private def ws_93 : List WKey := [(1,[273, 529, 4113]),(1,[289, 545, 4129]),(1,[8321]),(1,[266, 1034, 2058]),(1,[274, 322, 386, 1060, 2084]),(1,[274, 530, 4114, 1184, 2208]),(1,[8226]),(1,[386, 642, 1154, 2178, 4226, 8212, 8260]),(1,[268, 1036, 2060, 8204]),(1,[1042, 2066, 292, 548, 4132]),(1,[392, 1160, 2184, 592, 4176]),(1,[352, 608, 1120, 2144, 4192]),(1,[1104, 2128, 8272, 416, 672, 4256])]
private theorem en_93 : enoughAvoid [73] (8226::8321::o) [] 1 ws_93 = true := by decide +kernel
private theorem cl_93 : cliques (8226::8321::o) (ws_93.map Prod.snd) = true := by decide +kernel
theorem cap_93 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (8226::8321::o) ⊆ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs (ban:=[]) (by simp) en_93 cl_93
  change 1*v ≤ 13 at z
  omega

private def ws_94 : List WKey := [(4,[273, 529, 4113]),(4,[289, 545, 4129]),(4,[8321]),(4,[266, 2058, 8202]),(4,[1042]),(4,[290, 546, 4130, 8226, 2068, 2180, 2192]),(3,[322, 8258, 1156, 2180]),(1,[8258, 8260, 8272, 8288]),(3,[386, 642, 2178, 4226, 8212, 8260]),(1,[386, 642, 4226, 1060]),(4,[2082, 2178, 276, 532, 4116, 8212, 2208]),(4,[268, 1036, 2060, 8204]),(1,[322, 1060, 1156]),(1,[1060, 336, 592, 2128, 1184]),(1,[1060, 400, 656, 4240, 1120]),(4,[392, 1160, 2184, 4176, 4192]),(3,[336, 592, 2128, 4176, 8272, 1184]),(3,[400, 656, 2192, 4240, 1120, 8288])]
private theorem en_94 : enoughAvoid [73] (1042::8321::o) [] 4 ws_94 = true := by decide +kernel
private theorem cl_94 : cliques (1042::8321::o) (ws_94.map Prod.snd) = true := by decide +kernel
theorem cap_94 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (1042::8321::o) ⊆ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs (ban:=[]) (by simp) en_94 cl_94
  change 4*v ≤ 53 at z
  omega

private def ws_95 : List WKey := [(4,[273, 529, 4113]),(4,[289, 545, 4129]),(4,[8321]),(4,[266, 2058, 8202]),(4,[274, 530, 4114, 8210, 2084, 2180, 2208]),(4,[1058]),(3,[322, 8258, 1156, 2180]),(1,[8258, 8260, 8272, 8288]),(1,[386, 642, 4226, 1044]),(3,[386, 642, 2178, 4226, 8228, 8260]),(4,[2066, 2178, 292, 548, 4132, 8228, 2192]),(4,[268, 1036, 2060, 8204]),(1,[322, 1044, 1156]),(1,[1044, 1168, 352, 608, 2144]),(1,[1044, 1104, 416, 672, 4256]),(4,[392, 1160, 2184, 4176, 4192]),(3,[1104, 8272, 416, 672, 2208, 4256]),(3,[1168, 352, 608, 2144, 4192, 8288])]
private theorem en_95 : enoughAvoid [73] (1058::8321::o) [] 4 ws_95 = true := by decide +kernel
private theorem cl_95 : cliques (1058::8321::o) (ws_95.map Prod.snd) = true := by decide +kernel
theorem cap_95 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (hs : (1058::8321::o) ⊆ H) : v ≤ 14 := by
  have z := physical_weighted_avoid_cap h (by decide +kernel) hs (ban:=[]) (by simp) en_95 cl_95
  change 4*v ≤ 53 at z
  omega
end ShanDenseSemantics.PaschW273Cert15
