import F2435Rep12C9
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p43 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,3,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,4,8,0,0,0,0]),(3, #[0,0,5,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,9,0,0,0,10,0]),(13, #[0,0,0,0,0,0,0]),(7, #[0,0,0,11,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
def p44 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,6,0]),(8, #[3,0,5,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[7,0,10,11,0,0,0]),(12, #[0,0,8,9,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,0,0,0]),(12, #[0,0,13,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
theorem s12_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s12_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s12_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p45 : FanoMRV.Plan := #[(3, #[0,2,4,6,0,18,0]),(13, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,0,8,13,0,0,0]),(4, #[0,9,11,0,0,0,0]),(2, #[0,10,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,12,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,14,16,0,0,0,0]),(2, #[0,15,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,17,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,19,20,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,21,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
end ShanDenseSearch.Fano2435.Rep12
