import U3NDefs
namespace ShanDenseSemantics.PaschU3Norm
open ShanDenseSearch
private theorem part0 : (List.range 8).all (pointOK 193 0 0) = true := by decide +kernel
private theorem part1 : (List.range 8).all (pointOK 193 0 1) = true := by decide +kernel
private theorem part2 : (List.range 8).all (pointOK 193 0 2) = true := by decide +kernel
private theorem part3 : (List.range 8).all (pointOK 193 0 3) = true := by decide +kernel
private theorem part4 : (List.range 8).all (pointOK 193 0 4) = true := by decide +kernel
private theorem part5 : (List.range 8).all (pointOK 193 0 5) = true := by decide +kernel
private theorem part6 : (List.range 8).all (pointOK 193 0 6) = true := by decide +kernel
private theorem part7 : (List.range 8).all (pointOK 193 0 7) = true := by decide +kernel
theorem okP193_0 : (List.range 8).all (fun j=>(List.range 8).all (pointOK 193 0 j)) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  change j ∈ [0,1,2,3,4,5,6,7] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
end ShanDenseSemantics.PaschU3Norm

