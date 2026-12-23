import F2435Rep21C0
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q9 : FanoMRV.check 4 (block ps) p9 18 0 [608,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_9 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q9
def p10 : FanoMRV.Plan := #[(4, #[0,2,12,0,0,0,0]),(10, #[3,0,0,9,0,0,0]),(2, #[4,7,0,0,0,0,0]),(5, #[5,0,0,0,0,0,0]),(6, #[0,6,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(7, #[0,0,0,8,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,10,0,0,0,0,0]),(7, #[11,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[13,0,0,19,0,0,0]),(2, #[14,0,17,0,0,0,0]),(5, #[15,0,0,0,0,0,0]),(6, #[0,16,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(11, #[0,0,0,18,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,20,0,0,0,0]),(11, #[21,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q10 : FanoMRV.check 4 (block ps) p10 18 0 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_10 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q10
theorem s21_8 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s21_9 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s21_10 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p12 : FanoMRV.Plan := #[(4, #[0,2,8,0,13,0,0]),(10, #[3,0,0,5,0,0,0]),(3, #[4,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(3, #[7,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,9,0,0,11]),(14, #[10,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[12,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,14,0,0,16]),(13, #[0,0,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q12 : FanoMRV.check 4 (block ps) p12 18 0 [608,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_12 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q12
def p13 : FanoMRV.Plan := #[(4, #[0,2,11,0,0,0,0]),(10, #[3,0,0,8,0,0,0]),(2, #[4,6,0,0,0,0,0]),(5, #[0,5,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(7, #[0,0,0,7,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,9,0,0,0,0,0]),(14, #[0,0,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[12,0,0,17,0,0,0]),(2, #[13,0,15,0,0,0,0]),(5, #[0,14,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(11, #[0,0,0,16,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,18,0,0,0,0]),(10, #[0,0,19,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q13 : FanoMRV.check 4 (block ps) p13 18 0 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q13
end ShanDenseSearch.Fano2435.Rep21
