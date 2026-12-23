import F2435Rep9C14
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 8 [146,274,530,1042,2066,4114,8210] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 146 = false := by decide +kernel
    simp [err] at ha
  · exact s9_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 530 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 530 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 1042 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 1042 = false := by decide +kernel
    simp [err] at ha
  · exact s9_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p70 : FanoMRV.Plan := #[(10, #[2,0,0,0,13,0,0]),(3, #[0,0,3,0,4,9,0]),(4, #[0,0,0,0,0,0,0]),(4, #[5,0,0,0,8,0,0]),(12, #[6,0,0,0,0,0,0]),(13, #[0,0,0,0,0,7,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[10,0,0,0,0,12,0]),(12, #[0,0,0,0,0,11,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,16,0]),(3, #[0,0,0,0,15,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,17,0]),(12, #[0,0,0,0,0,0,0])]
theorem q70 : FanoMRV.check 4 (block ps) p70 18 0 [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q70
def p71 : FanoMRV.Plan := #[(4, #[0,0,2,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p72 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(4, #[3,0,0,0,4,0,0]),(14, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
def p73 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(4, #[3,0,0,0,0,4,0]),(14, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
end ShanDenseSearch.Fano2435.Rep9
