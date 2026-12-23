import F2435Rep20C0
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p9 : FanoMRV.Plan := #[(3, #[0,2,5,0,8,0,0]),(4, #[3,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[6,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,9,12,0,15,0,0]),(13, #[0,0,0,10,0,0,0]),(8, #[11,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,13,0,0,0]),(12, #[14,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(5, #[16,18,0,0,0,0,0]),(8, #[0,17,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[19,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q9 : FanoMRV.check 4 (block ps) p9 18 0 [608,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_9 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q9
def p10 : FanoMRV.Plan := #[(3, #[0,2,6,0,0,0,0]),(5, #[0,0,0,0,0,0,3]),(10, #[0,0,4,0,0,0,0]),(4, #[0,0,0,0,0,5,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,7]),(14, #[0,0,8,0,0,0,0]),(4, #[0,0,0,0,0,9,0]),(13, #[0,0,0,0,0,0,0])]
theorem q10 : FanoMRV.check 4 (block ps) p10 18 0 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_10 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q10
theorem s20_8 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s20_9 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s20_10 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1537,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1537,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p12 : FanoMRV.Plan := #[(2, #[0,2,9,0,0,0,0]),(14, #[3,0,0,6,0,0,0]),(4, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,5]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,8]),(7, #[0,0,0,0,0,0,0]),(10, #[10,0,0,13,0,0,0]),(4, #[0,11,0,0,0,0,0]),(14, #[0,0,0,0,0,0,12]),(11, #[0,0,0,0,0,0,0]),(4, #[0,14,0,0,0,0,0]),(14, #[0,0,0,0,0,0,15]),(11, #[0,0,0,0,0,0,0])]
theorem q12 : FanoMRV.check 4 (block ps) p12 18 0 [608,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_12 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q12
def p13 : FanoMRV.Plan := #[(3, #[0,2,6,0,0,0,0]),(6, #[0,0,0,0,0,0,3]),(10, #[0,0,4,0,0,0,0]),(4, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,7]),(14, #[0,0,8,0,0,0,0]),(4, #[0,0,0,0,9,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q13 : FanoMRV.check 4 (block ps) p13 18 0 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q13
end ShanDenseSearch.Fano2435.Rep20
