import FQPencilPin1Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t408 : Array Src := #[.base (.sameRow 3 288 544),.base (.sameRow 3 320 385),.base (.sameRow 3 528 544),.base (.sameRow 3 544 576),.base (.sameRow 3 544 640),.base (.sameRow 3 544 768),.base (.sameBlock 0 1 48),.base (.sameBlock 0 1 72),.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 144),.base (.sameBlock 0 1 160),.base (.sameBlock 0 1 192)]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src420 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 420 := sourceExtend h (src408 h) ok408
private def t420 : Array Src := #[.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 288),.base (.sameBlock 0 1 320),.base (.sameBlock 0 1 385),.base (.sameBlock 0 1 514),.base (.twoTriples 0 1 25 97),.base (.twoTriples 0 1 25 385),.base (.twoTriples 0 1 97 25),.base (.twoTriples 0 1 97 385),.base (.twoTriples 0 1 385 25),.base (.twoTriples 0 1 385 97),.base (.sameBlock 0 2 20)]
private theorem ok420 : sourceBatch canon pool i pins db 420 t420=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src420 h) ok420
private def t432 : Array Src := #[.base (.sameBlock 0 2 36),.base (.sameBlock 0 2 48),.base (.sameBlock 0 2 68),.base (.sameBlock 0 2 80),.base (.sameBlock 0 2 132),.base (.sameBlock 0 2 144),.base (.sameBlock 0 2 160),.base (.sameBlock 0 2 192),.base (.sameBlock 0 2 260),.base (.sameBlock 0 2 272),.base (.sameBlock 0 2 288),.base (.sameBlock 0 2 320)]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src444 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 444 := sourceExtend h (src432 h) ok432
private def t444 : Array Src := #[.base (.sameBlock 0 2 385),.base (.sameBlock 0 2 514),.base (.twoTriples 0 2 25 7),.base (.twoTriples 0 2 25 97),.base (.twoTriples 0 2 25 385),.base (.twoTriples 0 2 97 7),.base (.twoTriples 0 2 385 7),.base (.twoTriples 0 2 385 97),.base (.sameBlock 0 3 20),.base (.sameBlock 0 3 68),.base (.sameBlock 0 3 72),.base (.sameBlock 0 3 80)]
private theorem ok444 : sourceBatch canon pool i pins db 444 t444=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src444 h) ok444
private def t456 : Array Src := #[.base (.sameBlock 0 3 132),.base (.sameBlock 0 3 136),.base (.sameBlock 0 3 144),.base (.sameBlock 0 3 192),.base (.sameBlock 0 3 260),.base (.sameBlock 0 3 272),.base (.sameBlock 0 3 320),.base (.sameBlock 0 3 385),.base (.sameBlock 0 3 514),.base (.twoTriples 0 3 25 7),.base (.twoTriples 0 3 25 385),.base (.twoTriples 0 3 97 7)]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src468 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 468 := sourceExtend h (src456 h) ok456
private def t468 : Array Src := #[.base (.twoTriples 0 3 97 25),.base (.twoTriples 0 3 97 385),.base (.twoTriples 0 3 385 7),.base (.twoTriples 0 3 385 25),.base (.sameBlock 1 2 18),.base (.sameBlock 1 2 34),.base (.sameBlock 1 2 48),.base (.sameBlock 1 2 66),.base (.sameBlock 1 2 80),.base (.sameBlock 1 2 130),.base (.sameBlock 1 2 144),.base (.sameBlock 1 2 160)]
private theorem ok468 : sourceBatch canon pool i pins db 468 t468=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src468 h) ok468
private def t480 : Array Src := #[.base (.sameBlock 1 2 192),.base (.sameBlock 1 2 258),.base (.sameBlock 1 2 272),.base (.sameBlock 1 2 288),.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 385),.base (.sameBlock 1 2 516),.base (.twoTriples 1 2 25 7),.base (.twoTriples 1 2 25 97),.base (.twoTriples 1 2 25 385),.base (.twoTriples 1 2 385 7),.base (.twoTriples 1 2 385 97)]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src492 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 492 := sourceExtend h (src480 h) ok480
private def t492 : Array Src := #[.base (.sameBlock 1 3 10),.base (.sameBlock 1 3 18),.base (.sameBlock 1 3 25),.base (.sameBlock 1 3 66),.base (.sameBlock 1 3 72),.base (.sameBlock 1 3 80),.base (.sameBlock 1 3 130),.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 144),.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 258),.base (.sameBlock 1 3 264)]
private theorem ok492 : sourceBatch canon pool i pins db 492 t492=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src492 h) ok492
end FQPencilPin1
