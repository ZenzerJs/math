import FQPencilPin0Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t300 : Array Src := #[.base (.sameRow 2 25 385),.base (.sameRow 2 34 544),.base (.sameRow 2 36 544),.base (.sameRow 2 40 544),.base (.sameRow 2 48 544),.base (.sameRow 2 66 68),.base (.sameRow 2 66 72),.base (.sameRow 2 66 80),.base (.sameRow 2 66 130),.base (.sameRow 2 66 192),.base (.sameRow 2 66 258),.base (.sameRow 2 66 320)]
private theorem ok300 : sourceBatch canon pool i pins db 300 t300=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src300 h) ok300
private def t312 : Array Src := #[.base (.sameRow 2 68 72),.base (.sameRow 2 68 80),.base (.sameRow 2 68 132),.base (.sameRow 2 68 192),.base (.sameRow 2 68 260),.base (.sameRow 2 68 320),.base (.sameRow 2 72 80),.base (.sameRow 2 72 136),.base (.sameRow 2 72 192),.base (.sameRow 2 72 264),.base (.sameRow 2 72 320),.base (.sameRow 2 80 144)]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src324 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 324 := sourceExtend h (src312 h) ok312
private def t324 : Array Src := #[.base (.sameRow 2 80 192),.base (.sameRow 2 80 272),.base (.sameRow 2 80 320),.base (.sameRow 2 97 544),.base (.sameRow 2 130 132),.base (.sameRow 2 130 136),.base (.sameRow 2 130 144),.base (.sameRow 2 130 192),.base (.sameRow 2 130 258),.base (.sameRow 2 132 136),.base (.sameRow 2 132 144),.base (.sameRow 2 132 192)]
private theorem ok324 : sourceBatch canon pool i pins db 324 t324=true := by decide +kernel
theorem src336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 336 := sourceExtend h (src324 h) ok324
private def t336 : Array Src := #[.base (.sameRow 2 132 260),.base (.sameRow 2 132 385),.base (.sameRow 2 136 144),.base (.sameRow 2 136 192),.base (.sameRow 2 136 264),.base (.sameRow 2 144 192),.base (.sameRow 2 144 272),.base (.sameRow 2 144 385),.base (.sameRow 2 160 544),.base (.sameRow 2 192 320),.base (.sameRow 2 258 260),.base (.sameRow 2 258 264)]
private theorem ok336 : sourceBatch canon pool i pins db 336 t336=true := by decide +kernel
theorem src348 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 348 := sourceExtend h (src336 h) ok336
private def t348 : Array Src := #[.base (.sameRow 2 258 272),.base (.sameRow 2 258 320),.base (.sameRow 2 258 385),.base (.sameRow 2 260 264),.base (.sameRow 2 260 272),.base (.sameRow 2 260 320),.base (.sameRow 2 260 385),.base (.sameRow 2 264 272),.base (.sameRow 2 264 320),.base (.sameRow 2 272 320),.base (.sameRow 2 272 385),.base (.sameRow 2 288 544)]
private theorem ok348 : sourceBatch canon pool i pins db 348 t348=true := by decide +kernel
theorem src360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 360 := sourceExtend h (src348 h) ok348
private def t360 : Array Src := #[.base (.sameRow 2 320 385),.base (.sameRow 2 516 544),.base (.sameRow 2 528 544),.base (.sameRow 2 544 576),.base (.sameRow 2 544 640),.base (.sameRow 2 544 768),.base (.sameRow 3 7 10),.base (.sameRow 3 7 12),.base (.sameRow 3 7 18),.base (.sameRow 3 7 20),.base (.sameRow 3 7 25),.base (.sameRow 3 7 34)]
private theorem ok360 : sourceBatch canon pool i pins db 360 t360=true := by decide +kernel
theorem src372 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 372 := sourceExtend h (src360 h) ok360
private def t372 : Array Src := #[.base (.sameRow 3 7 36),.base (.sameRow 3 7 66),.base (.sameRow 3 7 68),.base (.sameRow 3 7 97),.base (.sameRow 3 7 260),.base (.sameRow 3 10 12),.base (.sameRow 3 10 18),.base (.sameRow 3 10 25),.base (.sameRow 3 10 34),.base (.sameRow 3 10 40),.base (.sameRow 3 10 66),.base (.sameRow 3 10 72)]
private theorem ok372 : sourceBatch canon pool i pins db 372 t372=true := by decide +kernel
theorem src384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 384 := sourceExtend h (src372 h) ok372
private def t384 : Array Src := #[.base (.sameRow 3 10 258),.base (.sameRow 3 10 264),.base (.sameRow 3 12 20),.base (.sameRow 3 12 25),.base (.sameRow 3 12 36),.base (.sameRow 3 12 40),.base (.sameRow 3 12 68),.base (.sameRow 3 12 72),.base (.sameRow 3 12 260),.base (.sameRow 3 12 264),.base (.sameRow 3 18 20),.base (.sameRow 3 18 25)]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src396 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 396 := sourceExtend h (src384 h) ok384
private def t396 : Array Src := #[.base (.sameRow 3 18 34),.base (.sameRow 3 18 48),.base (.sameRow 3 18 66),.base (.sameRow 3 18 80),.base (.sameRow 3 18 258),.base (.sameRow 3 18 272),.base (.sameRow 3 20 25),.base (.sameRow 3 20 36),.base (.sameRow 3 20 48),.base (.sameRow 3 20 68),.base (.sameRow 3 20 80),.base (.sameRow 3 20 260)]
private theorem ok396 : sourceBatch canon pool i pins db 396 t396=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src396 h) ok396
end FQPencilPin0
