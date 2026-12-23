import F2435Rep18C26
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p111 : FanoMRV.Plan := #[(16, #[0,0,0,0,0,2,0]),(2, #[3,12,16,0,0,0,0]),(4, #[4,6,9,0,0,0,0]),(10, #[0,0,0,0,5,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,8]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(13, #[13,0,0,0,15,0,0]),(4, #[0,0,14,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[17,0,0,0,19,0,0]),(4, #[0,18,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [592,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
def p113 : FanoMRV.Plan := #[(2, #[2,7,15,0,0,0,0]),(3, #[0,3,5,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,6,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[8,0,14,0,0,0,0]),(13, #[9,0,0,0,0,12,0]),(14, #[0,0,10,0,0,0,0]),(4, #[0,0,11,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[16,22,0,0,0,0,0]),(9, #[17,0,0,0,0,20,0]),(10, #[0,0,18,0,0,0,0]),(4, #[0,19,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[21,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
theorem s18_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s18_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1568,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1568,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep18
