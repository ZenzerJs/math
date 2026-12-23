import M2424CutRange0
import M2424CutRange16
import M2424CutRange32
import M2424CutRange48
import M2424CutRange64
import M2424CutRange80
import M2424CutRange96
import M2424CutRange112
import M2424CutRange128
import M2424CutRange144
import M2424CutRange160
import M2424CutRange176
import M2424CutRange192
import M2424CutRange208
import M2424CutRange224
import M2424CutRange240
import M2424CutRange256
import M2424CutRange272
import M2424CutRange288
import M2424CutRange304
import M2424CutRange320
import M2424CutRange336
import M2424CutRange352
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem fullCover : PrefixOrbitCover 5 2 4 reps := by
  apply cover_pinned
  intro i hi W hW
  rw [recordsSize] at hi
  by_cases lt16 : i < 16
  · exact range0 i (by omega) lt16 hW
  by_cases lt32 : i < 32
  · exact range16 i (by omega) lt32 hW
  by_cases lt48 : i < 48
  · exact range32 i (by omega) lt48 hW
  by_cases lt64 : i < 64
  · exact range48 i (by omega) lt64 hW
  by_cases lt80 : i < 80
  · exact range64 i (by omega) lt80 hW
  by_cases lt96 : i < 96
  · exact range80 i (by omega) lt96 hW
  by_cases lt112 : i < 112
  · exact range96 i (by omega) lt112 hW
  by_cases lt128 : i < 128
  · exact range112 i (by omega) lt128 hW
  by_cases lt144 : i < 144
  · exact range128 i (by omega) lt144 hW
  by_cases lt160 : i < 160
  · exact range144 i (by omega) lt160 hW
  by_cases lt176 : i < 176
  · exact range160 i (by omega) lt176 hW
  by_cases lt192 : i < 192
  · exact range176 i (by omega) lt192 hW
  by_cases lt208 : i < 208
  · exact range192 i (by omega) lt208 hW
  by_cases lt224 : i < 224
  · exact range208 i (by omega) lt224 hW
  by_cases lt240 : i < 240
  · exact range224 i (by omega) lt240 hW
  by_cases lt256 : i < 256
  · exact range240 i (by omega) lt256 hW
  by_cases lt272 : i < 272
  · exact range256 i (by omega) lt272 hW
  by_cases lt288 : i < 288
  · exact range272 i (by omega) lt288 hW
  by_cases lt304 : i < 304
  · exact range288 i (by omega) lt304 hW
  by_cases lt320 : i < 320
  · exact range304 i (by omega) lt320 hW
  by_cases lt336 : i < 336
  · exact range320 i (by omega) lt336 hW
  by_cases lt352 : i < 352
  · exact range336 i (by omega) lt352 hW
  exact range352 i (by omega) hi hW
#print axioms fullCover
end ShanDenseSemantics.FanoMinus.M2424Census
