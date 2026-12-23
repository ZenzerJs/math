import F2435Rep18C21
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p91 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q91 : FanoMRV.check 4 (block ps) p91 18 0 [2564,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q91
def p94 : FanoMRV.Plan := #[(2, #[2,7,15,0,0,0,0]),(3, #[0,3,5,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,6,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[8,0,14,0,0,0,0]),(12, #[9,0,0,0,0,12,0]),(14, #[0,0,10,0,0,0,0]),(4, #[0,0,11,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[16,22,0,0,0,0,0]),(8, #[17,0,0,0,0,20,0]),(10, #[0,0,18,0,0,0,0]),(4, #[0,19,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[21,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q94 : FanoMRV.check 4 (block ps) p94 18 0 [4192,2128,2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_94 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q94
theorem s18_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2128,2568,1552,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1552,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1552,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1552,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1552,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1552,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1552,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1552,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1552,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1552,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s18_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1552,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1552,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p95 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,0,0]),(2, #[3,12,16,0,0,0,0]),(4, #[4,6,9,0,0,0,0]),(10, #[0,0,0,0,5,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,8]),(8, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,10,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(12, #[13,0,0,0,15,0,0]),(4, #[0,0,14,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[17,0,0,0,19,0,0]),(4, #[0,18,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q95 : FanoMRV.check 4 (block ps) p95 18 0 [4176,2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q95
end ShanDenseSearch.Fano2435.Rep18
