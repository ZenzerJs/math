import F2435Rep13C8
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p41 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,11,0]),(7, #[3,0,0,0,7,0,0]),(11, #[0,0,0,0,4,0,0]),(13, #[5,0,0,0,0,0,0]),(9, #[0,0,0,0,0,6,0]),(12, #[0,0,0,0,0,0,0]),(11, #[8,0,0,0,0,0,0]),(13, #[0,0,0,0,0,9,0]),(9, #[10,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[12,0,15,20,0,0,0]),(3, #[0,13,14,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(3, #[0,16,18,0,0,0,0]),(11, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,19,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[21,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,22]),(14, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
def p42 : FanoMRV.Plan := #[(8, #[2,0,5,6,0,0,0]),(12, #[0,0,3,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(12, #[0,0,8,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
theorem s13_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s13_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s13_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p43 : FanoMRV.Plan := #[(3, #[0,2,4,6,0,14,0]),(13, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,0,8,11,0,0,0]),(4, #[0,9,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,12,13,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,15,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,17,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
end ShanDenseSearch.Fano2435.Rep13
