import F2435Rep12C20
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p92 : FanoMRV.Plan := #[(16, #[2,0,6,0,0,8,0]),(4, #[0,0,0,0,0,3,0]),(3, #[0,4,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,7]),(11, #[0,0,0,0,0,0,0]),(8, #[0,9,0,0,10,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q92 : FanoMRV.check 4 (block ps) p92 18 0 [8209,1104,4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,1104,4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q92
theorem s12_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s12_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p93 : FanoMRV.Plan := #[(5, #[2,0,0,11,0,0,0]),(9, #[0,0,3,4,7,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,5,0,0,0]),(11, #[0,6,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,8,0,0]),(8, #[0,0,0,9,0,0,0]),(14, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,12,13,17,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,14,0,0,0,0]),(12, #[15,0,0,0,0,0,0]),(11, #[0,16,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,18,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q93 : FanoMRV.check 4 (block ps) p93 18 0 [8272,4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8272,4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q93
end ShanDenseSearch.Fano2435.Rep12
