import F2435Rep2C18
namespace ShanDenseSearch.Fano2435.Rep2
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s2_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s2_55 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p90 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q90 : FanoMRV.check 4 (block ps) p90 18 0 [2562,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q90
def p91 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q91 : FanoMRV.check 4 (block ps) p91 18 0 [2564,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q91
def p92 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,8,0]),(16, #[0,0,0,0,0,3,0]),(10, #[4,6,0,0,0,0,0]),(14, #[0,5,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[0,0,9,0,0,0,0]),(8, #[0,10,0,0,13,0,14]),(13, #[11,0,0,0,0,0,0]),(4, #[12,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q92 : FanoMRV.check 4 (block ps) p92 18 0 [2568,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q92
def p93 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q93 : FanoMRV.check 4 (block ps) p93 18 0 [2592,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q93
end ShanDenseSearch.Fano2435.Rep2
