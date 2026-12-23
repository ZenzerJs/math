import SplitPhysical
namespace ShanDenseSemantics.PaschSplitCut
open ShanDenseSearch
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def r73_011old : List Mask := paschPartialSeed [73] ++ [8449,4610,3074]
def r73_011key0 : List Key := [[529],[1057,2081,4129],[1153,2177,4225,324,8260],[266,274,322,2084,2208],[290,386,1044,2068,4116,8212,416],[8226,276,388,400],[8322,8324,8328,8336,8352],[268,524,1036,2060,4108,8204],[292,548,4132,8228,1168,2192],[392,648,1160,2184,8328,4176,4192],[4232,4240,352,608,1120,2144,8288],[336,1104,2128,8272,672,4256],[8202,8210,8258,1060,1184]]
theorem r73_011cov0 : covered [73] (529 :: r73_011old) [] r73_011key0 = true := by decide +kernel
theorem r73_011cl0 : cliques (529 :: r73_011old) r73_011key0 = true := by decide +kernel
def r73_011key1 : List Key := [[1041],[545,2081,4129],[641,2177,4225,324,8260],[266,274,322,4132,4256],[290,8212,8324,8336],[8226,8322,276,532,2068,4116,8352],[386,388,392,400,416],[268,524,1036,2060,4108,8204],[292,1060,2084,8228,656,4240],[392,648,1160,4232,8328,2128,2144],[2184,2192,352,608,1120,4192,8288],[336,592,4176,8272,1184,2208],[8202,8210,8258,548,672]]
theorem r73_011cov1 : covered [73] (1041 :: r73_011old) [] r73_011key1 = true := by decide +kernel
theorem r73_011cl1 : cliques (1041 :: r73_011old) r73_011key1 = true := by decide +kernel
def r73_011key2 : List Key := [[2065],[545,1057,4129],[641,1153,4225,324,8260],[8202,8210,8258,4132,4256],[290,8212,8324,8336],[8226,8322,276,532,1044,4116,8352],[386,388,392,400,416],[268,524,1036,2060,4108,8204],[292,1060,2084,8228,656,4240],[392,648,2184,4232,8328,1104,1120],[1160,1168,352,608,2144,4192,8288],[336,592,4176,8272,1184,2208],[266,274,322,548,672]]
theorem r73_011cov2 : covered [73] (2065 :: r73_011old) [] r73_011key2 = true := by decide +kernel
theorem r73_011cl2 : cliques (2065 :: r73_011old) r73_011key2 = true := by decide +kernel
def r73_011key3 : List Key := [[4113],[545,1057,2081],[641,1153,2177,324,8260],[266,274,322,1060,1184],[8202,8210,8258,2084,2208],[290,386,532,1044,2068,8212,416],[8226,276,388,400],[8322,8324,8328,8336,8352],[268,524,1036,2060,4108,8204],[292,548,4132,8228,1168,2192],[392,1160,2184,4232,8328,592,608],[648,656,352,1120,2144,4192,8288],[336,1104,2128,8272,672,4256]]
theorem r73_011cov3 : covered [73] (4113 :: r73_011old) [] r73_011key3 = true := by decide +kernel
theorem r73_011cl3 : cliques (4113 :: r73_011old) r73_011key3 = true := by decide +kernel
def r73_011key4 : List Key := [[545,1057,2081,4129],[641,1153,2177,4225,324,8260],[266,274,290,322,386],[8202,8210,8226,8258,8322],[268,524,1036,2060,4108,8204],[276,532,2068,4116,1184,8352],[1044,8212,416,672,2208,4256],[292,548,1060,2084,4132,8228],[388,8324],[392,648,1160,4232,8328,2128,2144],[2184,336,592,1104,4176,8272,2208],[1060,400,656,2192,4240,8336,1120],[1168,2192,352,608,4192,8288]]
theorem r73_011cov4 : covered [73] r73_011old [529,1041,2065,4113] r73_011key4 = true := by decide +kernel
theorem r73_011cl4 : cliques r73_011old r73_011key4 = true := by decide +kernel
theorem excluder73_011 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [73] E)
    (h8449 : 8449 ∈ H) (h4610 : 4610 ∈ H) (h3074 : 3074 ∈ H) : False := by
  have hs : r73_011old ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.perm.mem_iff.mp (List.mem_append_left _ ht)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  by_cases hx0 : 529 ∈ H
  · have hpos : (529 :: r73_011old) ⊆ H := List.cons_subset.mpr ⟨hx0,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_011cov0 r73_011cl0
    change 14 ≤ 13 at cap
    omega
  by_cases hx1 : 1041 ∈ H
  · have hpos : (1041 :: r73_011old) ⊆ H := List.cons_subset.mpr ⟨hx1,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_011cov1 r73_011cl1
    change 14 ≤ 13 at cap
    omega
  by_cases hx2 : 2065 ∈ H
  · have hpos : (2065 :: r73_011old) ⊆ H := List.cons_subset.mpr ⟨hx2,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_011cov2 r73_011cl2
    change 14 ≤ 13 at cap
    omega
  by_cases hx3 : 4113 ∈ H
  · have hpos : (4113 :: r73_011old) ⊆ H := List.cons_subset.mpr ⟨hx3,hs⟩
    have cap := physical_cover_cap h (by decide +kernel) hpos (ban := []) (by simp) r73_011cov3 r73_011cl3
    change 14 ≤ 13 at cap
    omega
  have hb : ∀ t ∈ ([529,1041,2065,4113] : List Mask), t ∉ H := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have cap := physical_cover_cap h (by decide +kernel) hs hb r73_011cov4 r73_011cl4
  change 14 ≤ 13 at cap
  omega
#print axioms excluder73_011
end ShanDenseSemantics.PaschSplitCut

