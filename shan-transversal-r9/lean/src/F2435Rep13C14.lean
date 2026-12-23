import F2435Rep13C13
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
theorem s13_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2312,1538,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2312,1538,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s13_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2312,1538,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2312,1538,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s13_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2312,1538,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2312,1538,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p65 : FanoMRV.Plan := #[(3, #[2,0,3,0,4,5,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
theorem s13_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s13_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep13
