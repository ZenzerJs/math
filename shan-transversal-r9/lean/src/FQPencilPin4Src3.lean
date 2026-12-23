import FQPencilPin4Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t300 : Array Src := #[.base (.sameRow 2 20 516),.base (.sameRow 2 25 40),.base (.sameRow 2 25 48),.base (.sameRow 2 25 72),.base (.sameRow 2 25 80),.base (.sameRow 2 25 97),.base (.sameRow 2 25 136),.base (.sameRow 2 25 144),.base (.sameRow 2 25 264),.base (.sameRow 2 25 385),.base (.sameRow 2 34 40),.base (.sameRow 2 34 48)]
private theorem ok300 : sourceBatch canon pool i pins db 300 t300=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src300 h) ok300
private def t312 : Array Src := #[.base (.sameRow 2 34 66),.base (.sameRow 2 34 130),.base (.sameRow 2 34 160),.base (.sameRow 2 34 258),.base (.sameRow 2 36 516),.base (.sameRow 2 40 48),.base (.sameRow 2 40 72),.base (.sameRow 2 40 97),.base (.sameRow 2 40 136),.base (.sameRow 2 40 160),.base (.sameRow 2 40 264),.base (.sameRow 2 40 288)]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src324 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 324 := sourceExtend h (src312 h) ok312
private def t324 : Array Src := #[.base (.sameRow 2 48 80),.base (.sameRow 2 48 97),.base (.sameRow 2 48 144),.base (.sameRow 2 48 160),.base (.sameRow 2 48 272),.base (.sameRow 2 48 288),.base (.sameRow 2 66 80),.base (.sameRow 2 66 97),.base (.sameRow 2 66 130),.base (.sameRow 2 66 192),.base (.sameRow 2 66 258),.base (.sameRow 2 66 320)]
private theorem ok324 : sourceBatch canon pool i pins db 324 t324=true := by decide +kernel
theorem src336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 336 := sourceExtend h (src324 h) ok324
private def t336 : Array Src := #[.base (.sameRow 2 68 516),.base (.sameRow 2 72 80),.base (.sameRow 2 72 97),.base (.sameRow 2 72 136),.base (.sameRow 2 72 264),.base (.sameRow 2 72 320),.base (.sameRow 2 80 97),.base (.sameRow 2 80 144),.base (.sameRow 2 80 192),.base (.sameRow 2 80 272),.base (.sameRow 2 80 320),.base (.sameRow 2 97 160)]
private theorem ok336 : sourceBatch canon pool i pins db 336 t336=true := by decide +kernel
theorem src348 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 348 := sourceExtend h (src336 h) ok336
private def t348 : Array Src := #[.base (.sameRow 2 97 192),.base (.sameRow 2 97 288),.base (.sameRow 2 97 320),.base (.sameRow 2 97 385),.base (.sameRow 2 130 136),.base (.sameRow 2 130 144),.base (.sameRow 2 130 160),.base (.sameRow 2 130 192),.base (.sameRow 2 130 258),.base (.sameRow 2 130 385),.base (.sameRow 2 132 516),.base (.sameRow 2 136 144)]
private theorem ok348 : sourceBatch canon pool i pins db 348 t348=true := by decide +kernel
theorem src360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 360 := sourceExtend h (src348 h) ok348
private def t360 : Array Src := #[.base (.sameRow 2 136 160),.base (.sameRow 2 136 192),.base (.sameRow 2 136 264),.base (.sameRow 2 136 385),.base (.sameRow 2 144 160),.base (.sameRow 2 144 192),.base (.sameRow 2 144 385),.base (.sameRow 2 160 192),.base (.sameRow 2 160 288),.base (.sameRow 2 160 385),.base (.sameRow 2 192 320),.base (.sameRow 2 192 385)]
private theorem ok360 : sourceBatch canon pool i pins db 360 t360=true := by decide +kernel
theorem src372 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 372 := sourceExtend h (src360 h) ok360
private def t372 : Array Src := #[.base (.sameRow 2 258 272),.base (.sameRow 2 258 385),.base (.sameRow 2 260 516),.base (.sameRow 2 264 288),.base (.sameRow 2 264 320),.base (.sameRow 2 272 288),.base (.sameRow 2 272 320),.base (.sameRow 2 272 385),.base (.sameRow 2 288 320),.base (.sameRow 2 288 385),.base (.sameRow 2 320 385),.base (.sameRow 2 516 520)]
private theorem ok372 : sourceBatch canon pool i pins db 372 t372=true := by decide +kernel
theorem src384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 384 := sourceExtend h (src372 h) ok372
private def t384 : Array Src := #[.base (.sameRow 2 516 528),.base (.sameRow 2 516 544),.base (.sameRow 2 516 576),.base (.sameRow 2 516 640),.base (.sameRow 2 516 768),.base (.sameRow 3 7 18),.base (.sameRow 3 7 20),.base (.sameRow 3 7 34),.base (.sameRow 3 7 36),.base (.sameRow 3 7 66),.base (.sameRow 3 7 68),.base (.sameRow 3 7 97)]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src396 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 396 := sourceExtend h (src384 h) ok384
private def t396 : Array Src := #[.base (.sameRow 3 7 130),.base (.sameRow 3 7 132),.base (.sameRow 3 7 258),.base (.sameRow 3 7 260),.base (.sameRow 3 7 385),.base (.sameRow 3 10 520),.base (.sameRow 3 12 520),.base (.sameRow 3 18 20),.base (.sameRow 3 18 34),.base (.sameRow 3 18 48),.base (.sameRow 3 18 66),.base (.sameRow 3 18 80)]
private theorem ok396 : sourceBatch canon pool i pins db 396 t396=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src396 h) ok396
end FQPencilPin4
