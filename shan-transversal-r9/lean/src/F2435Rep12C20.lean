import F2435Rep12C19
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · exact s12_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s12_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p86 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(4, #[0,0,0,0,3,6,0]),(3, #[0,0,4,0,0,5,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,7,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,13,0]),(3, #[0,0,11,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,14,0,15,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [4610,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
def p87 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,9,0]),(4, #[0,0,0,0,3,6,0]),(3, #[0,4,0,0,0,5,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,7,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,13,0]),(3, #[0,11,0,0,0,12,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,14,0,0,15,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q87 : FanoMRV.check 4 (block ps) p87 18 0 [4612,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q87
def p89 : FanoMRV.Plan := #[(5, #[0,0,0,2,0,0,9]),(3, #[3,5,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(3, #[0,10,13,0,0,0,0]),(12, #[0,0,0,11,0,0,0]),(14, #[0,0,0,0,0,0,12]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,14,0,0,0]),(10, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q89 : FanoMRV.check 4 (block ps) p89 18 0 [208,4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q89
def p91 : FanoMRV.Plan := #[(16, #[2,0,6,0,0,14,0]),(8, #[0,3,0,0,4,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,10,0,13]),(13, #[8,0,0,0,0,0,0]),(3, #[9,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,11,0,0]),(11, #[0,0,0,0,0,12,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,15,0,0,16,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q91 : FanoMRV.check 4 (block ps) p91 18 0 [145,1104,4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,1104,4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q91
end ShanDenseSearch.Fano2435.Rep12
