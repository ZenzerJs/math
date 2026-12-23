import F2435Rep11C10
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s11_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s11_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p47 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,16,0]),(12, #[3,0,0,5,0,0,0]),(9, #[0,0,0,0,0,4,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[7,0,0,9,0,0,0]),(13, #[0,0,0,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[11,0,0,14,0,0,0]),(4, #[0,12,13,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,15,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,17,0]),(9, #[0,0,0,0,18,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q47 : FanoMRV.check 4 (block ps) p47 18 0 [161,8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q47
def p48 : FanoMRV.Plan := #[(3, #[0,2,8,14,0,0,0]),(12, #[3,0,0,6,0,0,0]),(2, #[0,4,0,5,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(8, #[9,0,0,12,0,0,0]),(2, #[0,0,10,11,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,15,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q48 : FanoMRV.check 4 (block ps) p48 18 0 [289,8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q48
def p49 : FanoMRV.Plan := #[(4, #[0,2,3,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [2081,8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
def p50 : FanoMRV.Plan := #[(3, #[0,2,8,14,0,19,0]),(12, #[3,0,0,6,0,0,0]),(9, #[4,0,0,0,0,0,0]),(14, #[0,0,0,5,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(8, #[9,0,0,12,0,0,0]),(13, #[10,0,0,0,0,0,0]),(10, #[0,0,0,11,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[13,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(15, #[15,0,0,18,0,0,0]),(4, #[0,16,17,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q50 : FanoMRV.check 4 (block ps) p50 18 0 [4129,8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
end ShanDenseSearch.Fano2435.Rep11
