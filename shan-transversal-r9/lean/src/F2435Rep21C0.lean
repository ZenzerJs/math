import Fano2435Block
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def ps : List Nat := [1536,2560,6144,8448,8704]
def p2 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,6,0]),(12, #[0,0,0,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,7,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q2 : FanoMRV.check 4 (block ps) p2 18 0 [2562,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_2 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q2
def p3 : FanoMRV.Plan := #[(10, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q3 : FanoMRV.check 4 (block ps) p3 18 0 [2564,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_3 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q3
def p6 : FanoMRV.Plan := #[(4, #[0,2,8,0,0,0,0]),(14, #[0,0,0,3,0,0,5]),(12, #[0,0,0,0,0,0,4]),(7, #[0,0,0,0,0,0,0]),(12, #[0,0,0,6,0,0,0]),(11, #[0,0,0,0,0,7,0]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,9,0,0,11]),(8, #[0,0,0,0,0,0,10]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,12,0,0,0]),(7, #[0,0,0,0,0,13,0]),(3, #[0,0,0,0,0,0,0])]
theorem q6 : FanoMRV.check 4 (block ps) p6 18 0 [2144,592,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_6 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,592,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q6
def p7 : FanoMRV.Plan := #[(4, #[0,2,8,0,0,13,0]),(10, #[3,0,0,5,0,0,0]),(3, #[4,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(3, #[7,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,9,0,0,11]),(14, #[10,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[12,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,14,0,0,16]),(12, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q7 : FanoMRV.check 4 (block ps) p7 18 0 [4192,592,2568,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_7 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,592,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q7
theorem s21_5 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [592,2568,1537,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1537,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1537,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1537,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1537,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1537,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1537,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1537,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s21_6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_7 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [592,2568,1537,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1537,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p9 : FanoMRV.Plan := #[(4, #[0,2,8,0,0,0,0]),(14, #[0,0,0,3,0,0,5]),(13, #[0,0,0,0,0,0,4]),(7, #[0,0,0,0,0,0,0]),(13, #[0,0,0,6,0,0,0]),(11, #[0,0,0,0,0,7,0]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,9,0,0,11]),(9, #[0,0,0,0,0,0,10]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,0,12,0,0,0]),(7, #[0,0,0,0,0,13,0]),(3, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep21
