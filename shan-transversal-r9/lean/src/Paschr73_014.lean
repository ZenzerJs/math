import SplitPhysical
namespace ShanDenseSemantics.PaschSplitCut
open ShanDenseSearch
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def r73_014old : List Mask := paschPartialSeed [73] ++ [8449,4610,3088]
def r73_014key0 : List Key := [[4132],[529,4113],[545,1057,2081],[1153,2177,324,580,8260],[641,4225,322,1090,2114,8258],[266,1034,2058,8202],[268,524,1036,2060,8204],[276,8212,672,1184,2208],[392,4232,8328,608,1120,2144],[1160,2184,336,592,4176,8272],[290,1058,2082,8226,532,644,656],[656,4240,352,1120,2144,8288]]
theorem r73_014cov0 : covered [73] (4132 :: r73_014old) [] r73_014key0 = true := by decide +kernel
theorem r73_014cl0 : cliques (4132 :: r73_014old) r73_014key0 = true := by decide +kernel
def r73_014key1 : List Key := [[4164],[529,4113],[545,1057,2081,4129],[641,4225,322,1090,2114,8258],[266,1034,2058,8202],[274,276,336,1184,2208,4256],[8210,8212,8272,8336],[268,524,1036,2060,8204],[548,1060,2084,400,8336],[392,1160,2184,8328,592,608],[4232,4240,352,1120,2144,8288],[290,1058,2082,8226,532,644,656]]
theorem r73_014cov1 : covered [73] (4164 :: r73_014old) [] r73_014key1 = true := by decide +kernel
theorem r73_014cl1 : cliques (4164 :: r73_014old) r73_014key1 = true := by decide +kernel
def r73_014key2 : List Key := [[648],[529,532,592],[545,1057,2081,4129],[1153,2177,324,580,8260],[4225,322,1090,2114,8258,4228],[266,1034,2058,8202],[274,8210,548,1060,2084],[268,1036,2060,4108,8204],[4113,4116,4176,4240],[290,1058,2082,8226,4116,4228,4240],[386,1154,2178,8322,532,548,580],[548,400,8336,608],[276,8212,1184,2208,4256]]
theorem r73_014cov2 : covered [73] (648 :: r73_014old) [] r73_014key2 = true := by decide +kernel
theorem r73_014cl2 : cliques (648 :: r73_014old) r73_014key2 = true := by decide +kernel
def r73_014key3 : List Key := [[4192],[529,4113],[545,1057,2081],[641,4225,322,1090,2114,8258],[1153,2177,324,580,8260],[266,1034,2058,8202],[274,8210,672,1184,2208],[268,1036,2060,4108,8204],[529,532,592,656],[1154,2178,276,532,4116,8212],[386,8322,548,1060,2084],[290,1058,2082,8226,4116,4228,4240],[4232,336,8272]]
theorem r73_014cov3 : covered [73] (4192 :: r73_014old) [] r73_014key3 = true := by decide +kernel
theorem r73_014cl3 : cliques (4192 :: r73_014old) r73_014key3 = true := by decide +kernel
def r73_014key4 : List Key := [[529,4113],[545,1057,2081,4129],[641,1153,2177,4225,324,8260],[266,1034,2058,8202],[290,1058,2082,8226,532,4116],[322,1090,2114,8258,644,4228],[386,1154,2178,8322,532,548,580],[268,524,1036,2060,4108,8204],[1060,2084,400,656,4240,8336],[392,1160,2184,8328,592,4176],[4232,352,608,1120,2144,8288],[274,276,336,400],[8210,8212,8272,672,1184,2208,4256]]
theorem r73_014cov4 : covered [73] r73_014old [4132,4164,648,4192] r73_014key4 = true := by decide +kernel
theorem r73_014cl4 : cliques r73_014old r73_014key4 = true := by decide +kernel
theorem excluder73_014 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [73] E)
    (h8449 : 8449 ∈ H) (h4610 : 4610 ∈ H) (h3088 : 3088 ∈ H) : False := by
  have hs : r73_014old ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  by_cases hx0 : 4132 ∈ H
  · have hpos : (4132 :: r73_014old) ⊆ H := List.cons_subset.mpr ⟨hx0,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_014cov0 r73_014cl0
    change 14 ≤ 12 at cap
    omega
  by_cases hx1 : 4164 ∈ H
  · have hpos : (4164 :: r73_014old) ⊆ H := List.cons_subset.mpr ⟨hx1,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_014cov1 r73_014cl1
    change 14 ≤ 12 at cap
    omega
  by_cases hx2 : 648 ∈ H
  · have hpos : (648 :: r73_014old) ⊆ H := List.cons_subset.mpr ⟨hx2,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_014cov2 r73_014cl2
    change 14 ≤ 13 at cap
    omega
  by_cases hx3 : 4192 ∈ H
  · have hpos : (4192 :: r73_014old) ⊆ H := List.cons_subset.mpr ⟨hx3,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_014cov3 r73_014cl3
    change 14 ≤ 13 at cap
    omega
  have hb : ∀ t ∈ ([4132,4164,648,4192] : List Mask), t ∉ H := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have cap := physical_cover_cap h (by decide +kernel) hs hb r73_014cov4 r73_014cl4
  change 14 ≤ 13 at cap
  omega
#print axioms excluder73_014
end ShanDenseSemantics.PaschSplitCut

