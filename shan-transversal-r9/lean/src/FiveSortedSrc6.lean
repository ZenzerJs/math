import FiveSortedSrc5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t384 : Array Src := #[.base (.sameRow 1 129 257),.base (.sameRow 1 130 132),.base (.sameRow 1 130 136),.base (.sameRow 1 130 144),.base (.sameRow 1 130 160),.base (.sameRow 1 130 192),.base (.sameRow 1 130 258),.base (.sameRow 1 130 384)]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 392 := sourceExtend h (src384 h) ok384
private def t392 : Array Src := #[.base (.sameRow 1 130 514),.base (.sameRow 1 130 640),.base (.sameRow 1 132 136),.base (.sameRow 1 132 144),.base (.sameRow 1 132 160),.base (.sameRow 1 132 192),.base (.sameRow 1 132 260),.base (.sameRow 1 132 516)]
private theorem ok392 : sourceBatch canon pool i pins db 392 t392=true := by decide +kernel
theorem src400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 400 := sourceExtend h (src392 h) ok392
private def t400 : Array Src := #[.base (.sameRow 1 132 640),.base (.sameRow 1 136 144),.base (.sameRow 1 136 160),.base (.sameRow 1 136 192),.base (.sameRow 1 136 264),.base (.sameRow 1 136 384),.base (.sameRow 1 136 520),.base (.sameRow 1 136 640)]
private theorem ok400 : sourceBatch canon pool i pins db 400 t400=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src400 h) ok400
private def t408 : Array Src := #[.base (.sameRow 1 144 160),.base (.sameRow 1 144 192),.base (.sameRow 1 144 272),.base (.sameRow 1 144 384),.base (.sameRow 1 144 528),.base (.sameRow 1 144 640),.base (.sameRow 1 160 192),.base (.sameRow 1 160 288)]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 416 := sourceExtend h (src408 h) ok408
private def t416 : Array Src := #[.base (.sameRow 1 160 384),.base (.sameRow 1 160 544),.base (.sameRow 1 160 640),.base (.sameRow 1 192 320),.base (.sameRow 1 192 576),.base (.sameRow 1 257 258),.base (.sameRow 1 257 260),.base (.sameRow 1 257 264)]
private theorem ok416 : sourceBatch canon pool i pins db 416 t416=true := by decide +kernel
theorem src424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 424 := sourceExtend h (src416 h) ok416
private def t424 : Array Src := #[.base (.sameRow 1 257 272),.base (.sameRow 1 257 288),.base (.sameRow 1 257 320),.base (.sameRow 1 257 513),.base (.sameRow 1 257 768),.base (.sameRow 1 258 260),.base (.sameRow 1 258 264),.base (.sameRow 1 258 272)]
private theorem ok424 : sourceBatch canon pool i pins db 424 t424=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src424 h) ok424
private def t432 : Array Src := #[.base (.sameRow 1 258 288),.base (.sameRow 1 258 320),.base (.sameRow 1 258 514),.base (.sameRow 1 258 768),.base (.sameRow 1 260 264),.base (.sameRow 1 260 272),.base (.sameRow 1 260 288),.base (.sameRow 1 260 320)]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 440 := sourceExtend h (src432 h) ok432
private def t440 : Array Src := #[.base (.sameRow 1 260 516),.base (.sameRow 1 260 768),.base (.sameRow 1 264 272),.base (.sameRow 1 264 288),.base (.sameRow 1 264 320),.base (.sameRow 1 264 520),.base (.sameRow 1 264 768),.base (.sameRow 1 272 288)]
private theorem ok440 : sourceBatch canon pool i pins db 440 t440=true := by decide +kernel
theorem src448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 448 := sourceExtend h (src440 h) ok440
end FiveSorted
