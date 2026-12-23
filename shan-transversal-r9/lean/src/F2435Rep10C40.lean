import F2435Rep10C39
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p167 : FanoMRV.Plan := #[(3, #[0,2,7,0,12,0,0]),(13, #[3,5,0,0,0,0,0]),(8, #[4,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[6,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[8,10,0,0,0,0,0]),(12, #[9,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[11,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[13,15,0,0,0,0,0]),(13, #[0,14,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[16,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q167 : FanoMRV.check 4 (block ps) p167 18 0 [2144,4616,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_167 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q167
theorem s10_165 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_166 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s10_167 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p168 : FanoMRV.Plan := #[(9, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q168 : FanoMRV.check 4 (block ps) p168 18 0 [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_168 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q168
theorem s10_162 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s10_163 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_164 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_165 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_168 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p169 : FanoMRV.Plan := #[(4, #[0,2,3,4,5,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep10
