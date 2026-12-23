import F2435Rep11C13
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p61 : FanoMRV.Plan := #[(3, #[2,0,0,0,16,0,0]),(5, #[3,0,0,0,9,0,0]),(9, #[4,0,7,8,0,0,0]),(12, #[0,5,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[10,0,13,14,0,0,0]),(14, #[11,0,0,0,0,0,0]),(8, #[0,12,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,15,0,0,0]),(11, #[0,0,0,0,0,0,0]),(9, #[17,0,0,19,0,0,0]),(13, #[0,0,0,18,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
theorem s11_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s11_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p63 : FanoMRV.Plan := #[(3, #[0,2,6,10,16,0,0]),(13, #[3,0,0,5,0,0,0]),(8, #[0,0,0,0,0,4,0]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[7,0,0,9,0,0,0]),(12, #[0,0,0,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[11,0,0,14,0,0,0]),(4, #[0,12,13,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,15,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,18,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [145,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(3, #[0,2,8,14,0,0,0]),(13, #[3,0,0,6,0,0,0]),(2, #[0,4,0,5,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(9, #[9,0,0,12,0,0,0]),(2, #[0,0,10,11,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [273,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(4, #[0,2,3,4,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [2065,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
end ShanDenseSearch.Fano2435.Rep11
