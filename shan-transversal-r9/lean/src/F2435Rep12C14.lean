import F2435Rep12C13
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s12_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p59 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p61 : FanoMRV.Plan := #[(8, #[0,2,0,0,8,9,15]),(13, #[3,0,0,0,0,0,0]),(3, #[4,0,0,7,0,0,0]),(15, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(3, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[13,0,0,14,0,0,0]),(15, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(15, #[0,17,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
def p63 : FanoMRV.Plan := #[(10, #[2,0,0,0,10,0,0]),(4, #[3,0,0,5,0,0,0]),(12, #[4,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,6,8,0]),(15, #[0,7,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,9]),(8, #[0,0,0,0,0,0,0]),(8, #[11,15,0,0,0,0,17]),(9, #[0,12,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(16, #[0,0,0,0,0,0,0]),(13, #[16,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,18]),(15, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(9, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(16, #[0,0,0,0,3,4,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p66 : FanoMRV.Plan := #[(8, #[2,0,0,0,5,0,0]),(15, #[0,0,0,0,3,4,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4640,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep12
