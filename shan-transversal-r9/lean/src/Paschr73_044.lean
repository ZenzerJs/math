import SplitPhysical
namespace ShanDenseSemantics.PaschSplitCut
open ShanDenseSearch
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def r73_044old : List Mask := paschPartialSeed [73] ++ [8449,4624,3088]
def r73_044key0 : List Key := [[1153],[545,2081,4129],[266,522,1034,2058,4106,8202],[274,276,336,672,2208,4256,8352],[8210,8212,8272,416,672,2208,4256],[8210,8322,292,548,1060,2084,4132,8336],[290,546,1058,2082,4130,8226],[1058,1090,388,644,2180,4228,8324],[386,642,4226,8322,1092,2116],[268,524,1036,2060,4108,8204],[2058,2114,2178,292,1060,8228],[392,400,608,1120,2144,4192,8288],[648,2184,4232,8328,336,352]]
theorem r73_044cov0 : covered [73] (1153 :: r73_044old) [] r73_044key0 = true := by decide +kernel
theorem r73_044cl0 : cliques (1153 :: r73_044old) r73_044key0 = true := by decide +kernel
def r73_044key1 : List Key := [[2177],[545,1057,4129],[266,522,1034,2058,4106,8202],[274,8228,8324,8352],[8210,8212,8272,416,672,1184,4256],[8210,8322,292,548,1060,2084,4132,8336],[546,1058,2082,4130,8226,276,388,400],[1090,2114,388,644,4228,8324],[386,642,1154,4226,8322,2084,2116],[268,524,1036,2060,4108,8204],[290,2082,8226,1036,1092,1156],[392,400,608,1120,2144,4192,8288],[648,1160,4232,8328,336,352]]
theorem r73_044cov1 : covered [73] (2177 :: r73_044old) [] r73_044key1 = true := by decide +kernel
theorem r73_044cl1 : cliques (2177 :: r73_044old) r73_044key1 = true := by decide +kernel
def r73_044key2 : List Key := [[578],[545,1057,2081,4129],[641,4225,324,1092,2116,8260],[266,1034,2058,4106,8202],[8210,8212,8272,416,672,1184,2208],[290,1058,2082,4130,8226,644],[386,1154,4226,548,2084,8228],[268,524,1036,2060,8204],[274,276,336,672,1184,2208,8352],[8322,292,1060,8328,8336],[1154,2178,324,4164,8260],[392,400,1120,2144,4192,8288],[648,1160,2184,8328,336,352]]
theorem r73_044cov2 : covered [73] (578 :: r73_044old) [] r73_044key2 = true := by decide +kernel
theorem r73_044cl2 : cliques (578 :: r73_044old) r73_044key2 = true := by decide +kernel
def r73_044key3 : List Key := [[580],[545,1057,2081,4129],[1057,1058,8328,8336,1120],[641,4225,322,1090,2114,8258],[266,522,1034,2058,8202],[274,276,336,672,1184,2208,8352],[290,546,2082,8226,1156,4228],[2081,2082,392,400,2144],[1090,4162,388,2180,8324],[642,292,1060,2084,4132,8228],[268,1036,2060,4108,8204],[8210,8212,8272,416,672,1184,2208],[648,1160,2184,352,4192,8288]]
theorem r73_044cov3 : covered [73] (580 :: r73_044old) [] r73_044key3 = true := by decide +kernel
theorem r73_044cl3 : cliques (580 :: r73_044old) r73_044key3 = true := by decide +kernel
def r73_044key4 : List Key := [[545,1057,2081,4129],[641,4225,322,1090,2114,8258],[266,522,1034,2058,4106,8202],[274,386,548,1060,2084,4132,8228,400],[274,276,336,672,1184,2208,4256,8352],[8210,8212,8272,416,672,1184,2208,4256],[290,546,1058,2082,8226,4228],[4130,4162,388,644,1156,2180,8324],[642,1154,2178,4226,8322,276,292],[268,524,1036,2060,4108,8204],[324,580,1092,2116,4164,8260],[392,648,1160,2184,4232,8272,8288],[8328,8336,352,608,1120,2144,4192]]
theorem r73_044cov4 : covered [73] r73_044old [1153,2177,578,580] r73_044key4 = true := by decide +kernel
theorem r73_044cl4 : cliques r73_044old r73_044key4 = true := by decide +kernel
theorem excluder73_044 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [73] E)
    (h8449 : 8449 ∈ H) (h4624 : 4624 ∈ H) (h3088 : 3088 ∈ H) : False := by
  have hs : r73_044old ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  by_cases hx0 : 1153 ∈ H
  · have hpos : (1153 :: r73_044old) ⊆ H := List.cons_subset.mpr ⟨hx0,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_044cov0 r73_044cl0
    change 14 ≤ 13 at cap
    omega
  by_cases hx1 : 2177 ∈ H
  · have hpos : (2177 :: r73_044old) ⊆ H := List.cons_subset.mpr ⟨hx1,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_044cov1 r73_044cl1
    change 14 ≤ 13 at cap
    omega
  by_cases hx2 : 578 ∈ H
  · have hpos : (578 :: r73_044old) ⊆ H := List.cons_subset.mpr ⟨hx2,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_044cov2 r73_044cl2
    change 14 ≤ 13 at cap
    omega
  by_cases hx3 : 580 ∈ H
  · have hpos : (580 :: r73_044old) ⊆ H := List.cons_subset.mpr ⟨hx3,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_044cov3 r73_044cl3
    change 14 ≤ 13 at cap
    omega
  have hb : ∀ t ∈ ([1153,2177,578,580] : List Mask), t ∉ H := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have cap := physical_cover_cap h (by decide +kernel) hs hb r73_044cov4 r73_044cl4
  change 14 ≤ 13 at cap
  omega
#print axioms excluder73_044
end ShanDenseSemantics.PaschSplitCut

