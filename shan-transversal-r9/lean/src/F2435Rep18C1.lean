import F2435Rep18C0
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p9 : FanoMRV.Plan := #[(2, #[0,2,8,0,14,0,0]),(4, #[3,4,5,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(3, #[0,0,0,0,0,7,0]),(9, #[0,0,0,0,0,0,0]),(4, #[9,10,13,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,11]),(3, #[0,0,0,0,0,12,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[15,17,20,0,0,0,0]),(10, #[0,0,0,0,0,0,16]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,18]),(13, #[0,0,0,0,19,0,0]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,21]),(9, #[0,0,0,0,22,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q9 : FanoMRV.check 4 (block ps) p9 18 0 [608,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_9 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q9
def p11 : FanoMRV.Plan := #[(3, #[2,0,6,0,0,0,0]),(10, #[3,0,0,0,0,0,0]),(14, #[0,0,4,0,0,0,0]),(4, #[0,0,0,0,0,5,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q11 : FanoMRV.check 4 (block ps) p11 18 0 [4610,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_11 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q11
def p12 : FanoMRV.Plan := #[(3, #[2,6,0,0,0,0,0]),(14, #[3,0,0,0,0,0,0]),(10, #[0,0,4,0,0,0,0]),(4, #[0,0,0,0,0,5,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q12 : FanoMRV.check 4 (block ps) p12 18 0 [4612,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_12 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q12
def p13 : FanoMRV.Plan := #[(3, #[2,9,16,0,0,0,0]),(10, #[3,0,6,0,0,0,0]),(14, #[0,0,4,0,0,0,0]),(4, #[0,0,0,0,0,5,0]),(12, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,10,0,0,0,0]),(12, #[11,13,0,0,0,0,0]),(4, #[0,0,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(7, #[0,0,0,14,0,0,0]),(9, #[15,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(10, #[0,0,17,0,0,0,0]),(8, #[18,20,0,0,0,0,0]),(4, #[0,19,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[0,0,0,21,0,0,0]),(13, #[22,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q13 : FanoMRV.check 4 (block ps) p13 18 0 [4624,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q13
theorem s18_10 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s18_11 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_12 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s18_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4192,2128,2568,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep18
