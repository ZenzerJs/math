import FQPencilPin0Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t408 : Array Src := #[.base (.sameRow 3 20 272),.base (.sameRow 3 25 40),.base (.sameRow 3 25 48),.base (.sameRow 3 25 72),.base (.sameRow 3 25 80),.base (.sameRow 3 25 97),.base (.sameRow 3 25 264),.base (.sameRow 3 25 272),.base (.sameRow 3 34 36),.base (.sameRow 3 34 40),.base (.sameRow 3 34 48),.base (.sameRow 3 34 66)]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src420 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 420 := sourceExtend h (src408 h) ok408
private def t420 : Array Src := #[.base (.sameRow 3 34 97),.base (.sameRow 3 34 258),.base (.sameRow 3 34 288),.base (.sameRow 3 36 40),.base (.sameRow 3 36 48),.base (.sameRow 3 36 68),.base (.sameRow 3 36 97),.base (.sameRow 3 36 260),.base (.sameRow 3 36 288),.base (.sameRow 3 40 48),.base (.sameRow 3 40 72),.base (.sameRow 3 40 97)]
private theorem ok420 : sourceBatch canon pool i pins db 420 t420=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src420 h) ok420
private def t432 : Array Src := #[.base (.sameRow 3 40 264),.base (.sameRow 3 40 288),.base (.sameRow 3 48 80),.base (.sameRow 3 48 97),.base (.sameRow 3 48 272),.base (.sameRow 3 48 288),.base (.sameRow 3 66 68),.base (.sameRow 3 66 72),.base (.sameRow 3 66 80),.base (.sameRow 3 66 97),.base (.sameRow 3 66 258),.base (.sameRow 3 66 320)]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src444 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 444 := sourceExtend h (src432 h) ok432
private def t444 : Array Src := #[.base (.sameRow 3 68 72),.base (.sameRow 3 68 80),.base (.sameRow 3 68 97),.base (.sameRow 3 68 260),.base (.sameRow 3 68 320),.base (.sameRow 3 72 80),.base (.sameRow 3 72 97),.base (.sameRow 3 72 264),.base (.sameRow 3 72 320),.base (.sameRow 3 80 97),.base (.sameRow 3 80 272),.base (.sameRow 3 80 320)]
private theorem ok444 : sourceBatch canon pool i pins db 444 t444=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src444 h) ok444
private def t456 : Array Src := #[.base (.sameRow 3 97 288),.base (.sameRow 3 97 320),.base (.sameRow 3 130 640),.base (.sameRow 3 132 640),.base (.sameRow 3 136 640),.base (.sameRow 3 144 640),.base (.sameRow 3 160 640),.base (.sameRow 3 192 640),.base (.sameRow 3 258 260),.base (.sameRow 3 258 264),.base (.sameRow 3 258 272),.base (.sameRow 3 258 320)]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src468 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 468 := sourceExtend h (src456 h) ok456
private def t468 : Array Src := #[.base (.sameRow 3 260 264),.base (.sameRow 3 260 272),.base (.sameRow 3 260 288),.base (.sameRow 3 260 320),.base (.sameRow 3 264 288),.base (.sameRow 3 264 320),.base (.sameRow 3 272 288),.base (.sameRow 3 272 320),.base (.sameRow 3 288 320),.base (.sameRow 3 385 640),.base (.sameRow 3 516 640),.base (.sameRow 3 528 640)]
private theorem ok468 : sourceBatch canon pool i pins db 468 t468=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src468 h) ok468
private def t480 : Array Src := #[.base (.sameRow 3 576 640),.base (.sameRow 3 640 768),.base (.sameBlock 0 1 20),.base (.sameBlock 0 1 36),.base (.sameBlock 0 1 48),.base (.sameBlock 0 1 68),.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 97),.base (.sameBlock 0 1 132),.base (.sameBlock 0 1 144),.base (.sameBlock 0 1 160),.base (.sameBlock 0 1 192)]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src492 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 492 := sourceExtend h (src480 h) ok480
private def t492 : Array Src := #[.base (.sameBlock 0 1 260),.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 288),.base (.sameBlock 0 1 320),.base (.sameBlock 0 1 385),.base (.sameBlock 0 1 514),.base (.twoTriples 0 1 25 7),.base (.twoTriples 0 1 25 97),.base (.twoTriples 0 1 25 385),.base (.twoTriples 0 1 97 7),.base (.twoTriples 0 1 97 385),.base (.twoTriples 0 1 385 7)]
private theorem ok492 : sourceBatch canon pool i pins db 492 t492=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src492 h) ok492
end FQPencilPin0
