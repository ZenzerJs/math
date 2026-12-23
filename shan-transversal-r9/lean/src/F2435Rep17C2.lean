import F2435Rep17C1
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s17_8 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s17_9 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s17_10 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p14 : FanoMRV.Plan := #[(2, #[0,2,12,0,0,0,0]),(4, #[0,0,3,0,9,0,0]),(14, #[4,0,0,6,0,0,0]),(8, #[0,0,0,5,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(8, #[0,0,0,8,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,10,0,0,0]),(14, #[11,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,13,0,0,19,0,0]),(10, #[14,0,0,16,0,0,0]),(12, #[0,0,0,15,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,17]),(12, #[0,0,0,18,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,20,0,0,0]),(10, #[21,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q14 : FanoMRV.check 4 (block ps) p14 18 0 [608,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_14 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q14
def p16 : FanoMRV.Plan := #[(2, #[0,0,2,0,0,7,0]),(10, #[3,0,0,5,0,0,0]),(12, #[0,0,0,4,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,6,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[8,0,0,11,0,0,0]),(6, #[9,0,0,0,0,0,0]),(13, #[0,0,0,10,0,0,0]),(5, #[0,0,0,0,0,0,0]),(3, #[0,12,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q16 : FanoMRV.check 4 (block ps) p16 18 0 [8706,2144,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8706,2144,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q16
def p17 : FanoMRV.Plan := #[(2, #[0,2,0,0,0,7,0]),(14, #[3,0,0,5,0,0,0]),(8, #[0,0,0,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,6,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[8,0,0,11,0,0,0]),(6, #[9,0,0,0,0,0,0]),(9, #[0,0,0,10,0,0,0]),(5, #[0,0,0,0,0,0,0]),(3, #[0,0,12,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q17 : FanoMRV.check 4 (block ps) p17 18 0 [8708,2144,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_17 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8708,2144,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q17
end ShanDenseSearch.Fano2435.Rep17
