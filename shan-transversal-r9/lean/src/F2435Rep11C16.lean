import F2435Rep11C15
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s11_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p68 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
def p71 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,0,0]),(15, #[3,0,0,0,11,0,0]),(4, #[4,0,8,0,0,0,0]),(14, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,6,0,0]),(2, #[0,0,0,0,7,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,9,0,10]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,12,14]),(3, #[0,0,0,0,0,13,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,15,0]),(5, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [274,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [274,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p72 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [2066,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2066,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
def p73 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,6,0]),(4, #[3,0,0,0,0,0,0]),(3, #[0,4,0,0,0,0,0]),(14, #[0,0,0,0,0,0,5]),(6, #[0,0,0,0,0,0,0]),(3, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [4114,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4114,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
def p74 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,2]),(3, #[3,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [8210,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8210,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
end ShanDenseSearch.Fano2435.Rep11
