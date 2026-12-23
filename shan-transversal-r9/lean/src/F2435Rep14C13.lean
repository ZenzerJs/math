import F2435Rep14C12
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q60 : FanoMRV.check 4 (block ps) p60 18 0 [4114,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4114,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q60
def p61 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,2]),(4, #[3,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [8210,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8210,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
theorem s14_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 8 [146,274,530,1042,2066,4114,8210] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 146 = false := by decide +kernel
    simp [err] at ha
  · exact s14_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 530 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 530 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 1042 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 1042 = false := by decide +kernel
    simp [err] at ha
  · exact s14_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p63 : FanoMRV.Plan := #[(10, #[2,0,0,0,12,0,0]),(3, #[3,0,0,5,0,0,0]),(12, #[4,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(11, #[6,0,10,0,0,0,0]),(15, #[0,7,0,0,0,0,9]),(16, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,11,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(8, #[13,17,0,0,0,0,20]),(9, #[0,14,0,0,0,0,15]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,16]),(16, #[0,0,0,0,0,0,0]),(13, #[18,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,19]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,21]),(15, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(9, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(16, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p66 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(15, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
end ShanDenseSearch.Fano2435.Rep14
