import F2435Rep10C4
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · exact s10_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [err] at ha
  · exact s10_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p24 : FanoMRV.Plan := #[(15, #[2,0,0,0,10,15,0]),(16, #[0,0,0,0,3,5,0]),(4, #[0,4,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,6,9,0,0,0,0]),(5, #[0,0,0,0,0,7,0]),(12, #[0,0,8,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(16, #[11,0,0,0,0,13,0]),(4, #[0,12,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(4, #[0,14,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[16,0,0,0,20,0,0]),(13, #[0,0,17,0,0,19,0]),(4, #[0,18,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,21,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [1036,138,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1036,138,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
def p25 : FanoMRV.Plan := #[(15, #[2,0,0,0,4,9,0]),(9, #[0,0,0,3,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[5,0,0,0,0,7,0]),(4, #[0,6,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,10,0]),(12, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [8204,138,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
end ShanDenseSearch.Fano2435.Rep10
