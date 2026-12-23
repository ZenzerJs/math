import Historical2537Cell00
import Historical2537Cell01
import Historical2537Cell02
import Historical2537Cell03
import Historical2537Cell04
import Historical2537Cell05
import Historical2537Cell06
import Historical2537Cell07
import Historical2537Cell08
import Historical2537Cell09
import Historical2537Cell10
import Historical2537Cell11
import Historical2537Cell12
import Historical2537Cell13
import Historical2537Cell14
import Historical2537Cell15
import Historical2537Cell16
import Historical2537Cell17
import Historical2537Cell18
import Historical2537Cell19
import Historical2537Cell20
import Historical2537Cell21
import Historical2537Cell22
import Historical2537Cell23
import Historical2537Cell24
import Historical2537Cell25
import Historical2537Cell26
import Historical2537Cell27
import Historical2537Cell28
import Historical2537Cell29
import Historical2537Cell30
import Historical2537Cell31
import Historical2537Cell32
import Historical2537Cell33
import Historical2537Cell34
import Historical2537Cell35
namespace ShanDenseSearch.Historical2537
open ShanDenseSemantics Fano13 Fano12 Fano2426Compact SharedPhysical22
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def entries : List PlanEntry := c0 ++ c3 ++ c6 ++ c9 ++ c12 ++ c15 ++ c18 ++ c21 ++ c24 ++ c27 ++ c30 ++ c33 ++ c36 ++ c39 ++ c42 ++ c45 ++ c48 ++ c51 ++ c54 ++ c57 ++ c60 ++ c63 ++ c66 ++ c69 ++ c72 ++ c75 ++ c78 ++ c81 ++ c84 ++ c87 ++ c90 ++ c93 ++ c96 ++ c99 ++ c102 ++ c105 ++ c108 ++ c111 ++ c114 ++ c117 ++ c120 ++ c123 ++ c126 ++ c129 ++ c132 ++ c135 ++ c138 ++ c141 ++ c144 ++ c147 ++ c150 ++ c153 ++ c156 ++ c159 ++ c162 ++ c165 ++ c168 ++ c171 ++ c174 ++ c177 ++ c180 ++ c183 ++ c186 ++ c189 ++ c192 ++ c195 ++ c198 ++ c201 ++ c204 ++ c207 ++ c210 ++ c213 ++ c216 ++ c219 ++ c222 ++ c225 ++ c228 ++ c231 ++ c234 ++ c237 ++ c240 ++ c243 ++ c246 ++ c249 ++ c252 ++ c255 ++ c258 ++ c261 ++ c264 ++ c267 ++ c270 ++ c273 ++ c276 ++ c279 ++ c282 ++ c285 ++ c288 ++ c291 ++ c294 ++ c297 ++ c300 ++ c303 ++ c306 ++ c309 ++ c312 ++ c315 ++ c318 ++ c321 ++ c324 ++ c327 ++ c330 ++ c333 ++ c336 ++ c339 ++ c342 ++ c345 ++ c348 ++ c351 ++ c354 ++ c357 ++ c360 ++ c363 ++ c366 ++ c369 ++ c372 ++ c375 ++ c378 ++ c381 ++ c384 ++ c387 ++ c390 ++ c393 ++ c396 ++ c399 ++ c402 ++ c405 ++ c408 ++ c411 ++ c414 ++ c417 ++ c420 ++ c423 ++ c426 ++ c429
theorem table_ok : entries.all (testEntry targets) = true := by
  simp only [entries, List.all_append,c0_ok,c3_ok,c6_ok,c9_ok,c12_ok,c15_ok,c18_ok,c21_ok,c24_ok,c27_ok,c30_ok,c33_ok,c36_ok,c39_ok,c42_ok,c45_ok,c48_ok,c51_ok,c54_ok,c57_ok,c60_ok,c63_ok,c66_ok,c69_ok,c72_ok,c75_ok,c78_ok,c81_ok,c84_ok,c87_ok,c90_ok,c93_ok,c96_ok,c99_ok,c102_ok,c105_ok,c108_ok,c111_ok,c114_ok,c117_ok,c120_ok,c123_ok,c126_ok,c129_ok,c132_ok,c135_ok,c138_ok,c141_ok,c144_ok,c147_ok,c150_ok,c153_ok,c156_ok,c159_ok,c162_ok,c165_ok,c168_ok,c171_ok,c174_ok,c177_ok,c180_ok,c183_ok,c186_ok,c189_ok,c192_ok,c195_ok,c198_ok,c201_ok,c204_ok,c207_ok,c210_ok,c213_ok,c216_ok,c219_ok,c222_ok,c225_ok,c228_ok,c231_ok,c234_ok,c237_ok,c240_ok,c243_ok,c246_ok,c249_ok,c252_ok,c255_ok,c258_ok,c261_ok,c264_ok,c267_ok,c270_ok,c273_ok,c276_ok,c279_ok,c282_ok,c285_ok,c288_ok,c291_ok,c294_ok,c297_ok,c300_ok,c303_ok,c306_ok,c309_ok,c312_ok,c315_ok,c318_ok,c321_ok,c324_ok,c327_ok,c330_ok,c333_ok,c336_ok,c339_ok,c342_ok,c345_ok,c348_ok,c351_ok,c354_ok,c357_ok,c360_ok,c363_ok,c366_ok,c369_ok,c372_ok,c375_ok,c378_ok,c381_ok,c384_ok,c387_ok,c390_ok,c393_ok,c396_ok,c399_ok,c402_ok,c405_ok,c408_ok,c411_ok,c414_ok,c417_ok,c420_ok,c423_ok,c426_ok,c429_ok,Bool.true_and]
theorem source_eq : entries.map Prod.fst = (choose 7 fAxes).flatMap (fun b => (choose 11 axesA3).map (fun a => (b,a))) := by decide +kernel
theorem physical2537 {H E : List Mask} (h : FanoSemanticRow 25 3 7 H E) : False := by
  obtain ⟨B,hB,A,hA,hit⟩ := physical_chosen3 (q:=7) (a:=11) h (by decide) (by decide)
  apply roster_actual (R:=B) (S:=A) table_ok
    (fun z hz => sub_of_axis_table (axes:=fAxes) (L:=z.1) (ll:=targets.map Prod.fst)
      (by decide +kernel) (List.mem_map.mpr ⟨z,hz,rfl⟩)) all_closed (of_row h)
  · exact (choose_spec.mp hB).1.subset
  · have inc : axesA3 ⊆ aAxes := by decide +kernel
    exact (choose_spec.mp hA).1.subset.trans inc
  · exact hit
  · rw [source_eq]
    exact List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨A,hA,rfl⟩⟩
#print physical2537
#print axioms physical2537
end ShanDenseSearch.Historical2537
