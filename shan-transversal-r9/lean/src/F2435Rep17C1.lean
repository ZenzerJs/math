import F2435Rep17C0
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p9 : FanoMRV.Plan := #[(4, #[0,2,11,0,0,0,0]),(2, #[0,0,3,0,8,0,0]),(14, #[0,0,0,4,0,0,6]),(13, #[0,0,0,0,0,0,5]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,7,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,9,0,0,0]),(14, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(2, #[0,12,0,0,17,0,0]),(10, #[0,0,0,13,0,0,15]),(9, #[0,0,0,0,0,0,14]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,16,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,18,0,0,0]),(10, #[0,0,0,0,0,0,19]),(8, #[0,0,0,0,0,0,0])]
theorem q9 : FanoMRV.check 4 (block ps) p9 18 0 [608,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_9 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q9
def p11 : FanoMRV.Plan := #[(2, #[0,0,2,0,7,0,0]),(10, #[3,0,0,5,0,0,0]),(13, #[0,0,0,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,6,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[8,0,0,11,0,0,0]),(5, #[9,0,0,0,0,0,0]),(12, #[0,0,0,10,0,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[0,12,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q11 : FanoMRV.check 4 (block ps) p11 18 0 [8706,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_11 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8706,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q11
def p12 : FanoMRV.Plan := #[(2, #[0,2,0,0,7,0,0]),(14, #[3,0,0,5,0,0,0]),(9, #[0,0,0,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,6,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[8,0,0,11,0,0,0]),(5, #[9,0,0,0,0,0,0]),(8, #[0,0,0,10,0,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q12 : FanoMRV.check 4 (block ps) p12 18 0 [8708,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_12 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8708,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q12
theorem s17_10 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8705,8706,8708,8712,8720,8736,8768] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8705 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8705 = false := by decide +kernel
    simp [err] at ha
  · exact s17_11 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_12 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8712 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8712 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8720 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8720 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8736 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8736 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8768 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 8768 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep17
