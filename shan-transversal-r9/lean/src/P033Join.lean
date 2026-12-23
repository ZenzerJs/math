import P033Rows0
import P033Rows1
import P033Rows2
import P033Rows3
import P033Rows4
import P033Rows5
import P033Rows6
import P033Rows7
import P033Force
namespace ShanDenseSemantics.Pasch033
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem exclude033 {H E : List Mask} (h : BBPhysical 24 3 3 14 H [193] E)
    (a : 8449 ∈ H) (b : 4616 ∈ H) (c : 3080 ∈ H) : False := by
  have hs : rootOld ⊆ H := base_subset h a b c
  obtain ⟨t,ht,hy⟩ := force0 h a b c
  obtain ⟨s,hs3,hz⟩ := force3 h a b c
  simp only [opts0,List.mem_cons,List.not_mem_nil,or_false] at ht
  simp only [opts3,List.mem_cons,List.not_mem_nil,or_false] at hs3
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br0_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br0_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br1_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br1_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br2_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br2_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br3_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br3_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br4_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br4_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br5_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br5_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br6_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br6_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
  · rcases hs3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact br7_0 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_1 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_2 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_3 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_4 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_5 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_6 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
    · exact br7_7 h (List.cons_subset.mpr ⟨hz,List.cons_subset.mpr ⟨hy,hs⟩⟩)
#print axioms exclude033
end ShanDenseSemantics.Pasch033
