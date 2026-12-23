import F2435Rep12C35
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_146 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_147 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · exact s12_148 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_153 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p154 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(12, #[0,0,0,0,0,3,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q154 : FanoMRV.check 4 (block ps) p154 18 0 [2336,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_154 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q154
theorem s12_145 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_146 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2312 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2312 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · exact s12_154 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
theorem s12_0 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 0 [1537,1538,1540,1544,1552,1568,1600] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_135 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_145 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [7,56,73,896,3200,12416,5376] 1600 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [7,56,73,896,3200,12416,5376] 1600 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep12
