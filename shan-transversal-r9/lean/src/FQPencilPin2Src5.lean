import FQPencilPin2Src4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t504 : Array Src := #[.base (.sameBlock 1 2 288),.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 516),.base (.twoTriples 1 2 25 7),.base (.twoTriples 1 2 25 97),.base (.twoTriples 1 2 25 385),.base (.twoTriples 1 2 97 7),.base (.twoTriples 1 2 97 385),.base (.twoTriples 1 2 385 7),.base (.twoTriples 1 2 385 97),.base (.sameBlock 1 3 10),.base (.sameBlock 1 3 34)]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src516 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 516 := sourceExtend h (src504 h) ok504
private def t516 : Array Src := #[.base (.sameBlock 1 3 40),.base (.sameBlock 1 3 66),.base (.sameBlock 1 3 72),.base (.sameBlock 1 3 97),.base (.sameBlock 1 3 130),.base (.sameBlock 1 3 136),.base (.sameBlock 1 3 160),.base (.sameBlock 1 3 192),.base (.sameBlock 1 3 258),.base (.sameBlock 1 3 264),.base (.sameBlock 1 3 288),.base (.sameBlock 1 3 320)]
private theorem ok516 : sourceBatch canon pool i pins db 516 t516=true := by decide +kernel
theorem src528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 528 := sourceExtend h (src516 h) ok516
private def t528 : Array Src := #[.base (.sameBlock 1 3 516),.base (.twoTriples 1 3 25 7),.base (.twoTriples 1 3 25 97),.base (.twoTriples 1 3 25 385),.base (.twoTriples 1 3 97 7),.base (.twoTriples 1 3 97 385),.base (.twoTriples 1 3 385 7),.base (.twoTriples 1 3 385 97),.base (.sameBlock 2 3 34),.base (.sameBlock 2 3 36),.base (.sameBlock 2 3 68),.base (.sameBlock 2 3 97)]
private theorem ok528 : sourceBatch canon pool i pins db 528 t528=true := by decide +kernel
theorem src540 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 540 := sourceExtend h (src528 h) ok528
private def t540 : Array Src := #[.base (.sameBlock 2 3 132),.base (.sameBlock 2 3 160),.base (.sameBlock 2 3 192),.base (.sameBlock 2 3 258),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 288),.base (.sameBlock 2 3 320),.base (.sameBlock 2 3 520),.base (.twoTriples 2 3 7 97),.base (.twoTriples 2 3 7 385),.base (.twoTriples 2 3 97 7),.base (.twoTriples 2 3 97 385)]
private theorem ok540 : sourceBatch canon pool i pins db 540 t540=true := by decide +kernel
theorem src552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 552 := sourceExtend h (src540 h) ok540
private def t552 : Array Src := #[.base (.twoTriples 2 3 385 7),.base (.twoTriples 2 3 385 97),.base (.forbidden [(0,80),(2,160),(3,264)]),.base (.forbidden [(1,80),(2,160),(3,264)]),.base (.forbidden [(0,160),(2,80),(3,264)]),.base (.forbidden [(0,264),(1,160),(2,80)]),.base (.forbidden [(0,264),(2,80),(3,160)]),.base (.forbidden [(1,264),(2,80),(3,160)]),.base (.forbidden [(0,192),(2,7),(3,528)]),.base (.forbidden [(1,192),(2,7),(3,528)]),.base (.forbidden [(0,320),(2,7),(3,528)]),.base (.forbidden [(1,320),(2,7),(3,528)])]
private theorem ok552 : sourceBatch canon pool i pins db 552 t552=true := by decide +kernel
theorem src564 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 564 := sourceExtend h (src552 h) ok552
private def t564 : Array Src := #[.base (.forbidden [(0,160),(2,7),(3,528)]),.base (.forbidden [(1,160),(2,7),(3,528)]),.base (.forbidden [(0,40),(1,192),(3,528)]),.base (.forbidden [(0,40),(2,192),(3,528)]),.base (.forbidden [(0,192),(1,40),(3,528)]),.base (.forbidden [(1,40),(2,192),(3,528)]),.base (.forbidden [(0,40),(1,320),(3,528)]),.base (.forbidden [(0,40),(2,320),(3,528)]),.base (.forbidden [(0,320),(1,40),(3,528)]),.base (.forbidden [(1,40),(2,320),(3,528)]),.base (.forbidden [(0,288),(2,520),(3,7)]),.base (.forbidden [(1,288),(2,520),(3,7)])]
private theorem ok564 : sourceBatch canon pool i pins db 564 t564=true := by decide +kernel
theorem src576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 576 := sourceExtend h (src564 h) ok564
private def t576 : Array Src := #[.base (.forbidden [(0,80),(1,160),(2,520)]),.base (.forbidden [(0,80),(2,520),(3,160)]),.base (.forbidden [(0,160),(1,80),(2,520)]),.base (.forbidden [(1,80),(2,520),(3,160)]),.base (.forbidden [(0,80),(1,288),(2,520)]),.base (.forbidden [(0,80),(2,520),(3,288)]),.base (.forbidden [(0,288),(1,80),(2,520)]),.base (.forbidden [(1,80),(2,520),(3,288)]),.base (.forbidden [(0,320),(2,520),(3,7)]),.base (.forbidden [(1,320),(2,520),(3,7)]),.base (.forbidden [(0,160),(2,520),(3,7)]),.base (.forbidden [(1,160),(2,520),(3,7)])]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src588 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 588 := sourceExtend h (src576 h) ok576
private def t588 : Array Src := #[.base (.forbidden [(0,40),(2,144),(3,320)]),.base (.forbidden [(1,40),(2,144),(3,320)]),.base (.forbidden [(0,144),(2,320),(3,40)]),.base (.forbidden [(1,144),(2,320),(3,40)]),.base (.forbidden [(0,320),(2,144),(3,40)]),.base (.forbidden [(0,160),(1,516),(2,258)]),.base (.forbidden [(0,160),(1,516),(3,258)]),.base (.forbidden [(1,516),(2,160),(3,258)]),.base (.forbidden [(1,516),(2,258),(3,160)]),.base (.forbidden [(0,144),(2,7),(3,288)]),.base (.forbidden [(1,144),(2,7),(3,288)]),.base (.forbidden [(0,144),(2,288),(3,7)])]
private theorem ok588 : sourceBatch canon pool i pins db 588 t588=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src588 h) ok588
end FQPencilPin2
