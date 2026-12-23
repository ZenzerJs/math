import F2435Rep12C10
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · exact s12_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p48 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,13,16]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(10, #[5,0,11,0,0,0,0]),(3, #[0,0,0,6,8,0,0]),(15, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(11, #[0,9,0,0,0,0,0]),(8, #[0,0,0,0,0,10,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[14,0,0,0,0,15,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(2, #[0,0,0,0,0,0,0])]
theorem q48 : FanoMRV.check 4 (block ps) p48 18 0 [273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q48
def p49 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,7,13]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(14, #[0,0,0,5,0,0,0]),(11, #[0,0,0,0,6,0,0]),(15, #[0,0,0,0,0,0,0]),(12, #[8,0,0,0,0,12,0]),(4, #[0,0,0,0,0,9,0]),(3, #[0,0,0,10,0,0,0]),(14, #[0,0,11,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(14, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [2065,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
def p50 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,9,13]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(10, #[5,0,7,0,0,0,0]),(4, #[0,0,0,0,6,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[10,0,0,0,0,0,0]),(3, #[0,0,0,11,0,0,0]),(2, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(2, #[0,0,0,15,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q50 : FanoMRV.check 4 (block ps) p50 18 0 [4113,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
def p51 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,9,14]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(4, #[0,0,5,7,0,0,0]),(3, #[0,0,0,6,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,8,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[10,0,0,0,0,12,0]),(3, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,13,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [8209,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
end ShanDenseSearch.Fano2435.Rep12
