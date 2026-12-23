import Fano2435Block
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def ps : List Nat := [1536,2304,2560,4608,6144]
def p5 : FanoMRV.Plan := #[(6, #[0,0,0,0,0,2,20]),(2, #[0,0,0,3,10,17,0]),(3, #[0,4,0,0,7,0,0]),(4, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(15, #[0,0,0,0,9,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,11,0,14,0,0,0]),(4, #[0,0,0,12,0,0,0]),(9, #[0,0,0,0,13,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,15,0,0,0,0,0]),(15, #[0,0,0,16,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,18,0,19,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,21,0]),(12, #[0,0,0,0,0,0,0])]
theorem q5 : FanoMRV.check 4 (block ps) p5 18 0 [145,4164,194,2305,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_5 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,4164,194,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q5
def p6 : FanoMRV.Plan := #[(6, #[2,0,0,0,0,0,20]),(2, #[0,0,0,3,10,13,0]),(3, #[0,4,0,0,0,7,0]),(4, #[0,0,0,0,0,5,0]),(8, #[0,0,0,0,6,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(16, #[0,0,0,0,9,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,11,0,12,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,14,0,17,0,0,0]),(4, #[0,0,0,15,0,0,0]),(8, #[0,0,0,0,16,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,18,0,0,0,0,0]),(16, #[0,0,0,19,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,21,0]),(8, #[0,0,0,0,0,0,0])]
theorem q6 : FanoMRV.check 4 (block ps) p6 18 0 [4113,4164,194,2305,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_6 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,4164,194,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q6
def p7 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q7 : FanoMRV.check 4 (block ps) p7 18 0 [8209,4164,194,2305,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_7 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,4164,194,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q7
theorem s0_4 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,194,2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s0_5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,194,2305,1537,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · exact s0_6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_7 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep0
