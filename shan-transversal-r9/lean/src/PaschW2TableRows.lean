import PaschW2TableDefs
namespace ShanDenseSemantics.PaschW2Normalize
open ShanDenseSearch PaschU3Norm
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem row73_0 : Fnums.all (rowOK 73 3073) = true := by decide +kernel
theorem row73_1 : Fnums.all (rowOK 73 3074) = true := by decide +kernel
theorem row73_2 : Fnums.all (rowOK 73 3076) = true := by decide +kernel
theorem row73_3 : Fnums.all (rowOK 73 3080) = true := by decide +kernel
theorem row73_4 : Fnums.all (rowOK 73 3088) = true := by decide +kernel
theorem row73_5 : Fnums.all (rowOK 73 3104) = true := by decide +kernel
theorem row73_6 : Fnums.all (rowOK 73 3136) = true := by decide +kernel
theorem row73_7 : Fnums.all (rowOK 73 3200) = true := by decide +kernel
theorem row73_8 : Fnums.all (rowOK 73 4609) = true := by decide +kernel
theorem row73_9 : Fnums.all (rowOK 73 4610) = true := by decide +kernel
theorem row73_10 : Fnums.all (rowOK 73 4612) = true := by decide +kernel
theorem row73_11 : Fnums.all (rowOK 73 4616) = true := by decide +kernel
theorem row73_12 : Fnums.all (rowOK 73 4624) = true := by decide +kernel
theorem row73_13 : Fnums.all (rowOK 73 4640) = true := by decide +kernel
theorem row73_14 : Fnums.all (rowOK 73 4672) = true := by decide +kernel
theorem row73_15 : Fnums.all (rowOK 73 4736) = true := by decide +kernel
theorem row73_16 : Fnums.all (rowOK 73 8449) = true := by decide +kernel
theorem row73_17 : Fnums.all (rowOK 73 8450) = true := by decide +kernel
theorem row73_18 : Fnums.all (rowOK 73 8452) = true := by decide +kernel
theorem row73_19 : Fnums.all (rowOK 73 8456) = true := by decide +kernel
theorem row73_20 : Fnums.all (rowOK 73 8464) = true := by decide +kernel
theorem row73_21 : Fnums.all (rowOK 73 8480) = true := by decide +kernel
theorem row73_22 : Fnums.all (rowOK 73 8512) = true := by decide +kernel
theorem row73_23 : Fnums.all (rowOK 73 8576) = true := by decide +kernel
theorem rows73 : Fnums.all (fun a => Fnums.all (rowOK 73 a)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  simp only [Fnums,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row73_0
  · exact row73_1
  · exact row73_2
  · exact row73_3
  · exact row73_4
  · exact row73_5
  · exact row73_6
  · exact row73_7
  · exact row73_8
  · exact row73_9
  · exact row73_10
  · exact row73_11
  · exact row73_12
  · exact row73_13
  · exact row73_14
  · exact row73_15
  · exact row73_16
  · exact row73_17
  · exact row73_18
  · exact row73_19
  · exact row73_20
  · exact row73_21
  · exact row73_22
  · exact row73_23
theorem row193_0 : Fnums.all (rowOK 193 3073) = true := by decide +kernel
theorem row193_1 : Fnums.all (rowOK 193 3074) = true := by decide +kernel
theorem row193_2 : Fnums.all (rowOK 193 3076) = true := by decide +kernel
theorem row193_3 : Fnums.all (rowOK 193 3080) = true := by decide +kernel
theorem row193_4 : Fnums.all (rowOK 193 3088) = true := by decide +kernel
theorem row193_5 : Fnums.all (rowOK 193 3104) = true := by decide +kernel
theorem row193_6 : Fnums.all (rowOK 193 3136) = true := by decide +kernel
theorem row193_7 : Fnums.all (rowOK 193 3200) = true := by decide +kernel
theorem row193_8 : Fnums.all (rowOK 193 4609) = true := by decide +kernel
theorem row193_9 : Fnums.all (rowOK 193 4610) = true := by decide +kernel
theorem row193_10 : Fnums.all (rowOK 193 4612) = true := by decide +kernel
theorem row193_11 : Fnums.all (rowOK 193 4616) = true := by decide +kernel
theorem row193_12 : Fnums.all (rowOK 193 4624) = true := by decide +kernel
theorem row193_13 : Fnums.all (rowOK 193 4640) = true := by decide +kernel
theorem row193_14 : Fnums.all (rowOK 193 4672) = true := by decide +kernel
theorem row193_15 : Fnums.all (rowOK 193 4736) = true := by decide +kernel
theorem row193_16 : Fnums.all (rowOK 193 8449) = true := by decide +kernel
theorem row193_17 : Fnums.all (rowOK 193 8450) = true := by decide +kernel
theorem row193_18 : Fnums.all (rowOK 193 8452) = true := by decide +kernel
theorem row193_19 : Fnums.all (rowOK 193 8456) = true := by decide +kernel
theorem row193_20 : Fnums.all (rowOK 193 8464) = true := by decide +kernel
theorem row193_21 : Fnums.all (rowOK 193 8480) = true := by decide +kernel
theorem row193_22 : Fnums.all (rowOK 193 8512) = true := by decide +kernel
theorem row193_23 : Fnums.all (rowOK 193 8576) = true := by decide +kernel
theorem rows193 : Fnums.all (fun a => Fnums.all (rowOK 193 a)) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  simp only [Fnums,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row193_0
  · exact row193_1
  · exact row193_2
  · exact row193_3
  · exact row193_4
  · exact row193_5
  · exact row193_6
  · exact row193_7
  · exact row193_8
  · exact row193_9
  · exact row193_10
  · exact row193_11
  · exact row193_12
  · exact row193_13
  · exact row193_14
  · exact row193_15
  · exact row193_16
  · exact row193_17
  · exact row193_18
  · exact row193_19
  · exact row193_20
  · exact row193_21
  · exact row193_22
  · exact row193_23
end ShanDenseSemantics.PaschW2Normalize
