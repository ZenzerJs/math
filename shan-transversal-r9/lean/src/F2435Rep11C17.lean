import F2435Rep11C16
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 8 [146,274,530,1042,2066,4114,8210] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 146 = false := by decide +kernel
    simp [err] at ha
  · exact s11_71 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 530 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 530 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2312,1538,7,56,73,896,3200,12416,5376] 1042 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2312,1538,7,56,73,896,3200,12416,5376] 1042 = false := by decide +kernel
    simp [err] at ha
  · exact s11_72 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_73 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p76 : FanoMRV.Plan := #[(10, #[2,0,0,0,7,0,0]),(3, #[3,0,0,0,5,6,0]),(14, #[0,0,0,4,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,10,0]),(8, #[9,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[11,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q76 : FanoMRV.check 4 (block ps) p76 18 0 [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q76
def p77 : FanoMRV.Plan := #[(3, #[0,0,2,0,0,0,0]),(8, #[3,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
def p78 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(3, #[3,0,0,0,4,0,0]),(14, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
def p79 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(3, #[3,0,0,0,0,4,0]),(14, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
end ShanDenseSearch.Fano2435.Rep11
