import F2435Rep12C11
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 145 = false := by decide +kernel
    simp [err] at ha
  · exact s12_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s12_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p53 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q53 : FanoMRV.check 4 (block ps) p53 18 0 [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q53
def p54 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
def p55 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,3,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,4,8,0,0,0,0]),(3, #[0,0,5,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,9,0,0,10,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[0,0,0,11,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
def p56 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,10,0]),(9, #[3,0,6,7,0,0,0]),(13, #[0,0,4,5,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[8,0,0,0,0,0,0]),(13, #[0,0,9,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[11,0,13,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
end ShanDenseSearch.Fano2435.Rep12
