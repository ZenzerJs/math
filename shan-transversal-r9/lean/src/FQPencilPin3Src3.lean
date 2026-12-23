import FQPencilPin3Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t300 : Array Src := #[.base (.sameRow 2 25 520),.base (.sameRow 2 34 36),.base (.sameRow 2 34 48),.base (.sameRow 2 34 66),.base (.sameRow 2 34 97),.base (.sameRow 2 34 130),.base (.sameRow 2 34 160),.base (.sameRow 2 34 258),.base (.sameRow 2 34 288),.base (.sameRow 2 36 48),.base (.sameRow 2 36 68),.base (.sameRow 2 36 97)]
private theorem ok300 : sourceBatch canon pool i pins db 300 t300=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src300 h) ok300
private def t312 : Array Src := #[.base (.sameRow 2 36 132),.base (.sameRow 2 36 160),.base (.sameRow 2 36 260),.base (.sameRow 2 36 288),.base (.sameRow 2 40 520),.base (.sameRow 2 48 144),.base (.sameRow 2 48 160),.base (.sameRow 2 48 272),.base (.sameRow 2 48 288),.base (.sameRow 2 66 68),.base (.sameRow 2 66 80),.base (.sameRow 2 66 130)]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src324 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 324 := sourceExtend h (src312 h) ok312
private def t324 : Array Src := #[.base (.sameRow 2 66 192),.base (.sameRow 2 66 258),.base (.sameRow 2 66 320),.base (.sameRow 2 68 80),.base (.sameRow 2 68 97),.base (.sameRow 2 68 132),.base (.sameRow 2 68 192),.base (.sameRow 2 68 260),.base (.sameRow 2 68 320),.base (.sameRow 2 72 520),.base (.sameRow 2 80 144),.base (.sameRow 2 80 192)]
private theorem ok324 : sourceBatch canon pool i pins db 324 t324=true := by decide +kernel
theorem src336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 336 := sourceExtend h (src324 h) ok324
private def t336 : Array Src := #[.base (.sameRow 2 80 272),.base (.sameRow 2 80 320),.base (.sameRow 2 97 160),.base (.sameRow 2 97 192),.base (.sameRow 2 97 288),.base (.sameRow 2 97 320),.base (.sameRow 2 97 385),.base (.sameRow 2 130 132),.base (.sameRow 2 130 144),.base (.sameRow 2 130 160),.base (.sameRow 2 130 192),.base (.sameRow 2 130 258)]
private theorem ok336 : sourceBatch canon pool i pins db 336 t336=true := by decide +kernel
theorem src348 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 348 := sourceExtend h (src336 h) ok336
private def t348 : Array Src := #[.base (.sameRow 2 130 385),.base (.sameRow 2 132 144),.base (.sameRow 2 132 160),.base (.sameRow 2 132 192),.base (.sameRow 2 132 260),.base (.sameRow 2 132 385),.base (.sameRow 2 136 520),.base (.sameRow 2 144 160),.base (.sameRow 2 144 192),.base (.sameRow 2 144 272),.base (.sameRow 2 144 385),.base (.sameRow 2 160 192)]
private theorem ok348 : sourceBatch canon pool i pins db 348 t348=true := by decide +kernel
theorem src360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 360 := sourceExtend h (src348 h) ok348
private def t360 : Array Src := #[.base (.sameRow 2 160 288),.base (.sameRow 2 160 385),.base (.sameRow 2 192 320),.base (.sameRow 2 192 385),.base (.sameRow 2 258 260),.base (.sameRow 2 258 272),.base (.sameRow 2 258 288),.base (.sameRow 2 258 320),.base (.sameRow 2 258 385),.base (.sameRow 2 260 272),.base (.sameRow 2 260 288),.base (.sameRow 2 260 320)]
private theorem ok360 : sourceBatch canon pool i pins db 360 t360=true := by decide +kernel
theorem src372 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 372 := sourceExtend h (src360 h) ok360
private def t372 : Array Src := #[.base (.sameRow 2 260 385),.base (.sameRow 2 264 520),.base (.sameRow 2 272 288),.base (.sameRow 2 272 320),.base (.sameRow 2 272 385),.base (.sameRow 2 288 320),.base (.sameRow 2 288 385),.base (.sameRow 2 320 385),.base (.sameRow 2 516 520),.base (.sameRow 2 520 528),.base (.sameRow 2 520 544),.base (.sameRow 2 520 576)]
private theorem ok372 : sourceBatch canon pool i pins db 372 t372=true := by decide +kernel
theorem src384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 384 := sourceExtend h (src372 h) ok372
private def t384 : Array Src := #[.base (.sameRow 2 520 640),.base (.sameRow 2 520 768),.base (.sameRow 3 7 18),.base (.sameRow 3 7 20),.base (.sameRow 3 7 25),.base (.sameRow 3 7 66),.base (.sameRow 3 7 130),.base (.sameRow 3 7 132),.base (.sameRow 3 7 258),.base (.sameRow 3 7 260),.base (.sameRow 3 7 385),.base (.sameRow 3 10 12)]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src396 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 396 := sourceExtend h (src384 h) ok384
private def t396 : Array Src := #[.base (.sameRow 3 10 25),.base (.sameRow 3 10 66),.base (.sameRow 3 10 72),.base (.sameRow 3 10 130),.base (.sameRow 3 10 136),.base (.sameRow 3 10 258),.base (.sameRow 3 10 264),.base (.sameRow 3 12 20),.base (.sameRow 3 12 25),.base (.sameRow 3 12 68),.base (.sameRow 3 12 72),.base (.sameRow 3 12 132)]
private theorem ok396 : sourceBatch canon pool i pins db 396 t396=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src396 h) ok396
end FQPencilPin3
