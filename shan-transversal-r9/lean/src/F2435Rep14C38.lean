import F2435Rep14C37
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_173 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [9217,9218,9220,9224,9232,9248,9280] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [8225,2305,1568,7,56,73,896,3200,12416,5376] 9217 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2305,1568,7,56,73,896,3200,12416,5376] 9217 = false := by decide +kernel
    simp [err] at ha
  · exact s14_174 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_175 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_176 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_177 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8225,2305,1568,7,56,73,896,3200,12416,5376] 9248 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2305,1568,7,56,73,896,3200,12416,5376] 9248 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8225,2305,1568,7,56,73,896,3200,12416,5376] 9280 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2305,1568,7,56,73,896,3200,12416,5376] 9280 = false := by decide +kernel
    simp [err] at ha
theorem s14_162 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_163 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s14_168 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_173 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p178 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(12, #[0,0,0,0,0,3,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q178 : FanoMRV.check 4 (block ps) p178 18 0 [2336,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_178 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q178
end ShanDenseSearch.Fano2435.Rep14
