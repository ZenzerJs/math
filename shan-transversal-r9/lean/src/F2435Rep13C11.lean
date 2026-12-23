import F2435Rep13C10
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 145 = false := by decide +kernel
    simp [err] at ha
  · exact s13_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s13_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p51 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(10, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(14, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
def p53 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,11,0]),(7, #[3,0,0,0,7,0,0]),(11, #[0,0,0,0,4,0,0]),(12, #[5,0,0,0,0,0,0]),(8, #[0,0,0,0,0,6,0]),(13, #[0,0,0,0,0,0,0]),(11, #[8,0,0,0,0,0,0]),(12, #[0,0,0,0,0,9,0]),(8, #[10,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[12,0,15,20,0,0,0]),(3, #[0,13,14,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(3, #[0,16,18,0,0,0,0]),(11, #[0,0,0,0,17,0,0]),(9, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,19,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[21,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,22]),(14, #[0,0,0,0,0,0,0])]
theorem q53 : FanoMRV.check 4 (block ps) p53 18 0 [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q53
def p54 : FanoMRV.Plan := #[(9, #[2,0,5,6,0,0,0]),(13, #[0,0,3,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[7,0,0,0,0,0,0]),(13, #[0,0,8,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
end ShanDenseSearch.Fano2435.Rep13
