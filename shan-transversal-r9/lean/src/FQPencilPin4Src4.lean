import FQPencilPin4Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t408 : Array Src := #[.base (.sameRow 3 18 130),.base (.sameRow 3 18 144),.base (.sameRow 3 18 258),.base (.sameRow 3 18 272),.base (.sameRow 3 20 36),.base (.sameRow 3 20 48),.base (.sameRow 3 20 68),.base (.sameRow 3 20 80),.base (.sameRow 3 20 132),.base (.sameRow 3 20 144),.base (.sameRow 3 20 260),.base (.sameRow 3 20 272)]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src420 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 420 := sourceExtend h (src408 h) ok408
private def t420 : Array Src := #[.base (.sameRow 3 25 520),.base (.sameRow 3 34 36),.base (.sameRow 3 34 48),.base (.sameRow 3 34 66),.base (.sameRow 3 34 97),.base (.sameRow 3 34 130),.base (.sameRow 3 34 160),.base (.sameRow 3 34 258),.base (.sameRow 3 34 288),.base (.sameRow 3 36 48),.base (.sameRow 3 36 68),.base (.sameRow 3 36 97)]
private theorem ok420 : sourceBatch canon pool i pins db 420 t420=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src420 h) ok420
private def t432 : Array Src := #[.base (.sameRow 3 36 132),.base (.sameRow 3 36 160),.base (.sameRow 3 36 260),.base (.sameRow 3 36 288),.base (.sameRow 3 40 520),.base (.sameRow 3 48 80),.base (.sameRow 3 48 97),.base (.sameRow 3 48 144),.base (.sameRow 3 48 160),.base (.sameRow 3 48 272),.base (.sameRow 3 48 288),.base (.sameRow 3 66 68)]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src444 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 444 := sourceExtend h (src432 h) ok432
private def t444 : Array Src := #[.base (.sameRow 3 66 80),.base (.sameRow 3 66 97),.base (.sameRow 3 66 130),.base (.sameRow 3 66 192),.base (.sameRow 3 66 258),.base (.sameRow 3 66 320),.base (.sameRow 3 68 80),.base (.sameRow 3 68 97),.base (.sameRow 3 68 132),.base (.sameRow 3 68 192),.base (.sameRow 3 68 260),.base (.sameRow 3 68 320)]
private theorem ok444 : sourceBatch canon pool i pins db 444 t444=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src444 h) ok444
private def t456 : Array Src := #[.base (.sameRow 3 72 520),.base (.sameRow 3 80 97),.base (.sameRow 3 80 144),.base (.sameRow 3 80 192),.base (.sameRow 3 80 272),.base (.sameRow 3 80 320),.base (.sameRow 3 97 160),.base (.sameRow 3 97 192),.base (.sameRow 3 97 288),.base (.sameRow 3 97 320),.base (.sameRow 3 97 385),.base (.sameRow 3 130 132)]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src468 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 468 := sourceExtend h (src456 h) ok456
private def t468 : Array Src := #[.base (.sameRow 3 130 144),.base (.sameRow 3 130 160),.base (.sameRow 3 130 192),.base (.sameRow 3 130 258),.base (.sameRow 3 130 385),.base (.sameRow 3 132 144),.base (.sameRow 3 132 160),.base (.sameRow 3 132 192),.base (.sameRow 3 132 260),.base (.sameRow 3 132 385),.base (.sameRow 3 136 520),.base (.sameRow 3 144 160)]
private theorem ok468 : sourceBatch canon pool i pins db 468 t468=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src468 h) ok468
private def t480 : Array Src := #[.base (.sameRow 3 144 192),.base (.sameRow 3 144 272),.base (.sameRow 3 160 192),.base (.sameRow 3 160 288),.base (.sameRow 3 160 385),.base (.sameRow 3 192 320),.base (.sameRow 3 192 385),.base (.sameRow 3 258 260),.base (.sameRow 3 258 272),.base (.sameRow 3 258 288),.base (.sameRow 3 258 320),.base (.sameRow 3 258 385)]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src492 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 492 := sourceExtend h (src480 h) ok480
private def t492 : Array Src := #[.base (.sameRow 3 260 272),.base (.sameRow 3 260 288),.base (.sameRow 3 260 320),.base (.sameRow 3 260 385),.base (.sameRow 3 264 520),.base (.sameRow 3 272 288),.base (.sameRow 3 272 320),.base (.sameRow 3 288 320),.base (.sameRow 3 288 385),.base (.sameRow 3 320 385),.base (.sameRow 3 520 528),.base (.sameRow 3 520 544)]
private theorem ok492 : sourceBatch canon pool i pins db 492 t492=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src492 h) ok492
end FQPencilPin4
