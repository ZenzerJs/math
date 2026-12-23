import F2435Rep20C21
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p97 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,5,0]),(3, #[0,3,0,0,0,0,0]),(8, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[6,0,0,0,0,0,0]),(3, #[0,7,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q97 : FanoMRV.check 4 (block ps) p97 18 0 [4612,2144,4176,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2144,4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q97
theorem s20_94 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s20_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
theorem s20_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s20_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep20
