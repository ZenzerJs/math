import F2435Rep10C12
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
def p56 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,9,0]),(3, #[0,3,6,0,0,0,0]),(7, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[7,0,0,0,0,0,0]),(7, #[0,0,0,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,10,12,0,0,0,0]),(14, #[0,0,11,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(10, #[0,0,13,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p58 : FanoMRV.Plan := #[(13, #[2,0,8,0,0,0,0]),(14, #[0,0,3,0,0,6,0]),(16, #[0,0,0,4,0,0,0]),(8, #[5,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q58 : FanoMRV.check 4 (block ps) p58 18 0 [6146,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6146,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q58
def p59 : FanoMRV.Plan := #[(9, #[2,0,8,0,0,0,0]),(10, #[0,0,3,0,0,6,0]),(16, #[0,0,0,4,0,0,0]),(12, #[5,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [6148,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6148,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p60 : FanoMRV.Plan := #[(16, #[2,0,6,0,0,0,0]),(9, #[0,0,3,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[7,0,0,9,0,0,0]),(13, #[0,0,0,8,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q60 : FanoMRV.check 4 (block ps) p60 18 0 [6152,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6152,4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q60
theorem s10_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [6145,6146,6148,6152,6160,6176,6208] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6145 = false := by decide +kernel
    simp [err] at ha
  · exact s10_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6160 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6160 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6176 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,4129,2336,1537,7,56,73,896,3200,12416,5376] 6208 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep10
