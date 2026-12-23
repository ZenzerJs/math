import F2435Rep14C20
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · exact s14_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s14_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p98 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,11,0]),(3, #[0,0,0,0,3,7,0]),(8, #[4,0,0,0,6,0,0]),(13, #[0,0,0,5,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,10,0,0]),(12, #[0,0,0,9,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,12,15,0]),(8, #[0,13,0,0,14,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,16,0,18,0,0,0]),(9, #[0,0,0,0,17,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[0,19,0,0,0,0,0]),(16, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q98 : FanoMRV.check 4 (block ps) p98 18 0 [4610,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q98
def p99 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,11,0]),(3, #[0,0,0,0,3,7,0]),(9, #[0,0,4,5,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[6,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,8,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,12,15,0]),(12, #[0,13,0,0,14,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,16,0,18,0,0,0]),(13, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[0,19,0,0,0,0,0]),(16, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q99 : FanoMRV.check 4 (block ps) p99 18 0 [4612,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q99
def p101 : FanoMRV.Plan := #[(5, #[0,0,0,2,0,0,14]),(16, #[0,0,3,8,0,13,0]),(4, #[0,4,6,0,0,0,0]),(8, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,7,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,9,11,0,0,0,0]),(3, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,12,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,15,17,0,0,0,0]),(13, #[0,0,0,0,16,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,18,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q101 : FanoMRV.check 4 (block ps) p101 18 0 [208,4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_101 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q101
def p102 : FanoMRV.Plan := #[(5, #[2,0,0,0,0,0,10]),(16, #[3,0,8,0,0,9,0]),(4, #[0,4,6,0,0,0,0]),(8, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,11,13,0,0,0,0]),(13, #[0,0,0,0,12,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,14,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q102 : FanoMRV.check 4 (block ps) p102 18 0 [1104,4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep14
