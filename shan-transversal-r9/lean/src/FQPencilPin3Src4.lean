import FQPencilPin3Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t408 : Array Src := #[.base (.sameRow 3 12 136),.base (.sameRow 3 12 260),.base (.sameRow 3 12 264),.base (.sameRow 3 18 20),.base (.sameRow 3 18 25),.base (.sameRow 3 18 66),.base (.sameRow 3 18 80),.base (.sameRow 3 18 130),.base (.sameRow 3 18 144),.base (.sameRow 3 18 258),.base (.sameRow 3 18 272),.base (.sameRow 3 20 25)]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src420 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 420 := sourceExtend h (src408 h) ok408
private def t420 : Array Src := #[.base (.sameRow 3 20 68),.base (.sameRow 3 20 80),.base (.sameRow 3 20 132),.base (.sameRow 3 20 144),.base (.sameRow 3 20 260),.base (.sameRow 3 20 272),.base (.sameRow 3 25 136),.base (.sameRow 3 25 144),.base (.sameRow 3 25 264),.base (.sameRow 3 25 272),.base (.sameRow 3 25 385),.base (.sameRow 3 34 544)]
private theorem ok420 : sourceBatch canon pool i pins db 420 t420=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src420 h) ok420
private def t432 : Array Src := #[.base (.sameRow 3 36 544),.base (.sameRow 3 40 544),.base (.sameRow 3 48 544),.base (.sameRow 3 66 68),.base (.sameRow 3 66 72),.base (.sameRow 3 66 80),.base (.sameRow 3 66 130),.base (.sameRow 3 66 192),.base (.sameRow 3 66 258),.base (.sameRow 3 66 320),.base (.sameRow 3 68 72),.base (.sameRow 3 68 80)]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src444 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 444 := sourceExtend h (src432 h) ok432
private def t444 : Array Src := #[.base (.sameRow 3 68 132),.base (.sameRow 3 68 192),.base (.sameRow 3 68 260),.base (.sameRow 3 68 320),.base (.sameRow 3 72 136),.base (.sameRow 3 72 192),.base (.sameRow 3 72 264),.base (.sameRow 3 72 320),.base (.sameRow 3 80 144),.base (.sameRow 3 80 192),.base (.sameRow 3 80 272),.base (.sameRow 3 80 320)]
private theorem ok444 : sourceBatch canon pool i pins db 444 t444=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src444 h) ok444
private def t456 : Array Src := #[.base (.sameRow 3 97 544),.base (.sameRow 3 130 132),.base (.sameRow 3 130 136),.base (.sameRow 3 130 144),.base (.sameRow 3 130 192),.base (.sameRow 3 130 258),.base (.sameRow 3 130 385),.base (.sameRow 3 132 136),.base (.sameRow 3 132 144),.base (.sameRow 3 132 192),.base (.sameRow 3 132 260),.base (.sameRow 3 132 385)]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src468 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 468 := sourceExtend h (src456 h) ok456
private def t468 : Array Src := #[.base (.sameRow 3 136 144),.base (.sameRow 3 136 192),.base (.sameRow 3 136 264),.base (.sameRow 3 144 192),.base (.sameRow 3 144 272),.base (.sameRow 3 144 385),.base (.sameRow 3 160 544),.base (.sameRow 3 192 320),.base (.sameRow 3 192 385),.base (.sameRow 3 258 260),.base (.sameRow 3 258 264),.base (.sameRow 3 258 272)]
private theorem ok468 : sourceBatch canon pool i pins db 468 t468=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src468 h) ok468
private def t480 : Array Src := #[.base (.sameRow 3 258 320),.base (.sameRow 3 258 385),.base (.sameRow 3 260 264),.base (.sameRow 3 260 272),.base (.sameRow 3 260 320),.base (.sameRow 3 260 385),.base (.sameRow 3 264 272),.base (.sameRow 3 264 320),.base (.sameRow 3 272 320),.base (.sameRow 3 272 385),.base (.sameRow 3 288 544),.base (.sameRow 3 320 385)]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src492 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 492 := sourceExtend h (src480 h) ok480
private def t492 : Array Src := #[.base (.sameRow 3 516 544),.base (.sameRow 3 528 544),.base (.sameRow 3 544 576),.base (.sameRow 3 544 640),.base (.sameRow 3 544 768),.base (.sameBlock 0 1 12),.base (.sameBlock 0 1 20),.base (.sameBlock 0 1 36),.base (.sameBlock 0 1 40),.base (.sameBlock 0 1 48),.base (.sameBlock 0 1 68),.base (.sameBlock 0 1 72)]
private theorem ok492 : sourceBatch canon pool i pins db 492 t492=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src492 h) ok492
end FQPencilPin3
