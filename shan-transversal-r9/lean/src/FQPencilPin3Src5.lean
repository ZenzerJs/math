import FQPencilPin3Src4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t504 : Array Src := #[.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 132),.base (.sameBlock 0 1 136),.base (.sameBlock 0 1 144),.base (.sameBlock 0 1 160),.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 260),.base (.sameBlock 0 1 264),.base (.sameBlock 0 1 272),.base (.sameBlock 0 1 288),.base (.sameBlock 0 1 320),.base (.sameBlock 0 2 18)]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src516 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 516 := sourceExtend h (src504 h) ok504
private def t516 : Array Src := #[.base (.sameBlock 0 2 20),.base (.sameBlock 0 2 34),.base (.sameBlock 0 2 36),.base (.sameBlock 0 2 48),.base (.sameBlock 0 2 66),.base (.sameBlock 0 2 68),.base (.sameBlock 0 2 80),.base (.sameBlock 0 2 130),.base (.sameBlock 0 2 132),.base (.sameBlock 0 2 144),.base (.sameBlock 0 2 160),.base (.sameBlock 0 2 192)]
private theorem ok516 : sourceBatch canon pool i pins db 516 t516=true := by decide +kernel
theorem src528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 528 := sourceExtend h (src516 h) ok516
private def t528 : Array Src := #[.base (.sameBlock 0 2 258),.base (.sameBlock 0 2 260),.base (.sameBlock 0 2 272),.base (.sameBlock 0 2 288),.base (.sameBlock 0 2 320),.base (.sameBlock 0 3 10),.base (.sameBlock 0 3 12),.base (.sameBlock 0 3 18),.base (.sameBlock 0 3 20),.base (.sameBlock 0 3 66),.base (.sameBlock 0 3 68),.base (.sameBlock 0 3 72)]
private theorem ok528 : sourceBatch canon pool i pins db 528 t528=true := by decide +kernel
theorem src540 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 540 := sourceExtend h (src528 h) ok528
private def t540 : Array Src := #[.base (.sameBlock 0 3 80),.base (.sameBlock 0 3 130),.base (.sameBlock 0 3 132),.base (.sameBlock 0 3 136),.base (.sameBlock 0 3 144),.base (.sameBlock 0 3 192),.base (.sameBlock 0 3 258),.base (.sameBlock 0 3 260),.base (.sameBlock 0 3 264),.base (.sameBlock 0 3 272),.base (.sameBlock 0 3 320),.base (.sameBlock 1 2 20)]
private theorem ok540 : sourceBatch canon pool i pins db 540 t540=true := by decide +kernel
theorem src552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 552 := sourceExtend h (src540 h) ok540
private def t552 : Array Src := #[.base (.sameBlock 1 2 36),.base (.sameBlock 1 2 48),.base (.sameBlock 1 2 68),.base (.sameBlock 1 2 80),.base (.sameBlock 1 2 97),.base (.sameBlock 1 2 132),.base (.sameBlock 1 2 144),.base (.sameBlock 1 2 160),.base (.sameBlock 1 2 192),.base (.sameBlock 1 2 260),.base (.sameBlock 1 2 272),.base (.sameBlock 1 2 288)]
private theorem ok552 : sourceBatch canon pool i pins db 552 t552=true := by decide +kernel
theorem src564 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 564 := sourceExtend h (src552 h) ok552
private def t564 : Array Src := #[.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 385),.base (.sameBlock 1 2 514),.base (.twoTriples 1 2 25 7),.base (.twoTriples 1 2 25 385),.base (.twoTriples 1 2 97 7),.base (.twoTriples 1 2 97 385),.base (.twoTriples 1 2 385 7),.base (.twoTriples 1 2 385 97),.base (.sameBlock 1 3 12),.base (.sameBlock 1 3 20),.base (.sameBlock 1 3 68)]
private theorem ok564 : sourceBatch canon pool i pins db 564 t564=true := by decide +kernel
theorem src576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 576 := sourceExtend h (src564 h) ok564
private def t576 : Array Src := #[.base (.sameBlock 1 3 72),.base (.sameBlock 1 3 80),.base (.sameBlock 1 3 132),.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 144),.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 260),.base (.sameBlock 1 3 264),.base (.sameBlock 1 3 272),.base (.sameBlock 1 3 320),.base (.sameBlock 1 3 385),.base (.sameBlock 1 3 514)]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src588 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 588 := sourceExtend h (src576 h) ok576
private def t588 : Array Src := #[.base (.twoTriples 1 3 25 385),.base (.twoTriples 1 3 97 7),.base (.twoTriples 1 3 97 25),.base (.twoTriples 1 3 97 385),.base (.twoTriples 1 3 385 7),.base (.twoTriples 1 3 385 25),.base (.sameBlock 2 3 18),.base (.sameBlock 2 3 20),.base (.sameBlock 2 3 66),.base (.sameBlock 2 3 68),.base (.sameBlock 2 3 80),.base (.sameBlock 2 3 130)]
private theorem ok588 : sourceBatch canon pool i pins db 588 t588=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src588 h) ok588
end FQPencilPin3
