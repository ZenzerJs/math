import F2435Rep18C17
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s18_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s18_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p75 : FanoMRV.Plan := #[(12, #[0,0,2,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q75 : FanoMRV.check 4 (block ps) p75 18 0 [2562,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q75
def p76 : FanoMRV.Plan := #[(8, #[0,0,2,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q76 : FanoMRV.check 4 (block ps) p76 18 0 [2564,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q76
def p77 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,6,0]),(9, #[0,0,0,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [2576,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
def p78 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [2592,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
end ShanDenseSearch.Fano2435.Rep18
