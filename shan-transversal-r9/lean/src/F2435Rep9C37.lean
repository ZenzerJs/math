import F2435Rep9C36
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_150 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2312 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2312 = false := by decide +kernel
    simp [err] at ha
  · exact s9_162 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p166 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,0,0]),(10, #[3,0,0,0,12,0,0]),(13, #[0,0,0,0,4,5,9]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,6,0]),(4, #[0,0,0,7,0,0,0]),(3, #[0,0,0,8,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[10,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,11]),(4, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,13,15]),(4, #[0,0,14,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,16,0]),(7, #[0,0,0,0,0,0,0])]
theorem q166 : FanoMRV.check 4 (block ps) p166 18 0 [290,161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_166 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [290,161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q166
def p167 : FanoMRV.Plan := #[(12, #[0,0,0,0,0,0,0])]
theorem q167 : FanoMRV.check 4 (block ps) p167 18 0 [2082,161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_167 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2082,161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q167
def p168 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,8,0]),(4, #[0,0,0,3,0,6,0]),(3, #[0,0,4,5,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,7,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,0,9,0,0,0]),(4, #[0,0,0,10,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q168 : FanoMRV.check 4 (block ps) p168 18 0 [4130,161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_168 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4130,161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q168
def p169 : FanoMRV.Plan := #[(12, #[0,0,0,0,0,0,2]),(3, #[0,0,0,3,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q169 : FanoMRV.check 4 (block ps) p169 18 0 [8226,161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_169 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8226,161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q169
end ShanDenseSearch.Fano2435.Rep9
