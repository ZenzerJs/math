import FiveSortedSrc4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t320 : Array Src := #[.base (.sameRow 1 42 288),.base (.sameRow 1 42 514),.base (.sameRow 1 42 520),.base (.sameRow 1 42 544),.base (.sameRow 1 49 67),.base (.sameRow 1 49 80),.base (.sameRow 1 49 96),.base (.sameRow 1 49 129)]
private theorem ok320 : sourceBatch canon pool i pins db 320 t320=true := by decide +kernel
theorem src328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 328 := sourceExtend h (src320 h) ok320
private def t328 : Array Src := #[.base (.sameRow 1 49 144),.base (.sameRow 1 49 160),.base (.sameRow 1 49 257),.base (.sameRow 1 49 272),.base (.sameRow 1 49 288),.base (.sameRow 1 49 513),.base (.sameRow 1 49 528),.base (.sameRow 1 49 544)]
private theorem ok328 : sourceBatch canon pool i pins db 328 t328=true := by decide +kernel
theorem src336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 336 := sourceExtend h (src328 h) ok328
private def t336 : Array Src := #[.base (.sameRow 1 67 68),.base (.sameRow 1 67 72),.base (.sameRow 1 67 80),.base (.sameRow 1 67 96),.base (.sameRow 1 67 129),.base (.sameRow 1 67 130),.base (.sameRow 1 67 192),.base (.sameRow 1 67 257)]
private theorem ok336 : sourceBatch canon pool i pins db 336 t336=true := by decide +kernel
theorem src344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 344 := sourceExtend h (src336 h) ok336
private def t344 : Array Src := #[.base (.sameRow 1 67 258),.base (.sameRow 1 67 320),.base (.sameRow 1 67 513),.base (.sameRow 1 67 514),.base (.sameRow 1 67 576),.base (.sameRow 1 68 72),.base (.sameRow 1 68 80),.base (.sameRow 1 68 96)]
private theorem ok344 : sourceBatch canon pool i pins db 344 t344=true := by decide +kernel
theorem src352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 352 := sourceExtend h (src344 h) ok344
private def t352 : Array Src := #[.base (.sameRow 1 68 132),.base (.sameRow 1 68 192),.base (.sameRow 1 68 260),.base (.sameRow 1 68 320),.base (.sameRow 1 68 516),.base (.sameRow 1 68 576),.base (.sameRow 1 72 80),.base (.sameRow 1 72 96)]
private theorem ok352 : sourceBatch canon pool i pins db 352 t352=true := by decide +kernel
theorem src360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 360 := sourceExtend h (src352 h) ok352
private def t360 : Array Src := #[.base (.sameRow 1 72 136),.base (.sameRow 1 72 192),.base (.sameRow 1 72 264),.base (.sameRow 1 72 320),.base (.sameRow 1 72 520),.base (.sameRow 1 72 576),.base (.sameRow 1 80 96),.base (.sameRow 1 80 144)]
private theorem ok360 : sourceBatch canon pool i pins db 360 t360=true := by decide +kernel
theorem src368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 368 := sourceExtend h (src360 h) ok360
private def t368 : Array Src := #[.base (.sameRow 1 80 192),.base (.sameRow 1 80 272),.base (.sameRow 1 80 320),.base (.sameRow 1 80 528),.base (.sameRow 1 80 576),.base (.sameRow 1 96 160),.base (.sameRow 1 96 192),.base (.sameRow 1 96 288)]
private theorem ok368 : sourceBatch canon pool i pins db 368 t368=true := by decide +kernel
theorem src376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 376 := sourceExtend h (src368 h) ok368
private def t376 : Array Src := #[.base (.sameRow 1 96 320),.base (.sameRow 1 96 544),.base (.sameRow 1 96 576),.base (.sameRow 1 129 132),.base (.sameRow 1 129 136),.base (.sameRow 1 129 144),.base (.sameRow 1 129 160),.base (.sameRow 1 129 192)]
private theorem ok376 : sourceBatch canon pool i pins db 376 t376=true := by decide +kernel
theorem src384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 384 := sourceExtend h (src376 h) ok376
end FiveSorted
