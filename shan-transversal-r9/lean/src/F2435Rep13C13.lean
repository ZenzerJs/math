import F2435Rep13C12
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s13_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p57 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
def p59 : FanoMRV.Plan := #[(8, #[0,2,0,0,8,9,15]),(13, #[3,0,0,0,0,0,0]),(3, #[4,0,0,7,0,0,0]),(15, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(3, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,0,0,0]),(3, #[0,0,0,14,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(4, #[17,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p61 : FanoMRV.Plan := #[(10, #[2,0,0,0,8,0,0]),(8, #[0,3,0,0,6,0,7]),(13, #[4,0,0,0,0,0,0]),(3, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[9,13,0,0,0,0,15]),(9, #[0,10,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,12]),(16, #[0,0,0,0,0,0,0]),(13, #[14,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(15, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
def p62 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(9, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q62
def p63 : FanoMRV.Plan := #[(9, #[2,0,0,0,7,0,0]),(16, #[0,0,0,0,3,5,0]),(12, #[4,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(8, #[2,0,0,0,7,0,0]),(15, #[0,0,0,0,3,5,0]),(13, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep13
