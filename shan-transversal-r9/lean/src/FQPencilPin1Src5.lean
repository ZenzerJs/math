import FQPencilPin1Src4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t504 : Array Src := #[.base (.sameBlock 1 3 272),.base (.sameBlock 1 3 320),.base (.sameBlock 1 3 385),.base (.sameBlock 1 3 516),.base (.twoTriples 1 3 25 7),.base (.twoTriples 1 3 25 385),.base (.twoTriples 1 3 97 7),.base (.twoTriples 1 3 97 25),.base (.twoTriples 1 3 97 385),.base (.twoTriples 1 3 385 7),.base (.twoTriples 1 3 385 25),.base (.sameBlock 2 3 18)]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src516 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 516 := sourceExtend h (src504 h) ok504
private def t516 : Array Src := #[.base (.sameBlock 2 3 20),.base (.sameBlock 2 3 68),.base (.sameBlock 2 3 80),.base (.sameBlock 2 3 130),.base (.sameBlock 2 3 132),.base (.sameBlock 2 3 144),.base (.sameBlock 2 3 192),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 272),.base (.sameBlock 2 3 320),.base (.sameBlock 2 3 520),.base (.twoTriples 2 3 7 25)]
private theorem ok516 : sourceBatch canon pool i pins db 516 t516=true := by decide +kernel
theorem src528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 528 := sourceExtend h (src516 h) ok516
private def t528 : Array Src := #[.base (.twoTriples 2 3 7 385),.base (.twoTriples 2 3 97 25),.base (.twoTriples 2 3 97 385),.base (.twoTriples 2 3 385 25),.base (.forbidden [(0,80),(2,160),(3,264)]),.base (.forbidden [(0,160),(1,80),(3,264)]),.base (.forbidden [(0,264),(1,80),(2,160)]),.base (.forbidden [(1,160),(2,80),(3,264)]),.base (.forbidden [(0,160),(2,7),(3,264)]),.base (.forbidden [(0,40),(2,18),(3,68)]),.base (.forbidden [(0,288),(2,520),(3,7)]),.base (.forbidden [(1,288),(2,520),(3,7)])]
private theorem ok528 : sourceBatch canon pool i pins db 528 t528=true := by decide +kernel
theorem src540 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 540 := sourceExtend h (src528 h) ok528
private def t540 : Array Src := #[.base (.forbidden [(0,80),(1,160),(2,520)]),.base (.forbidden [(0,160),(1,80),(2,520)]),.base (.forbidden [(0,160),(2,520),(3,80)]),.base (.forbidden [(1,160),(2,520),(3,80)]),.base (.forbidden [(0,80),(1,288),(2,520)]),.base (.forbidden [(0,288),(1,80),(2,520)]),.base (.forbidden [(0,288),(2,520),(3,80)]),.base (.forbidden [(1,288),(2,520),(3,80)]),.base (.forbidden [(0,320),(2,520),(3,7)]),.base (.forbidden [(1,320),(2,520),(3,7)]),.base (.forbidden [(0,160),(2,520),(3,7)]),.base (.forbidden [(1,160),(2,520),(3,7)])]
private theorem ok540 : sourceBatch canon pool i pins db 540 t540=true := by decide +kernel
theorem src552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 552 := sourceExtend h (src540 h) ok540
private def t552 : Array Src := #[.base (.forbidden [(0,40),(2,320),(3,144)]),.base (.forbidden [(1,40),(2,144),(3,320)]),.base (.forbidden [(1,40),(2,320),(3,144)]),.base (.forbidden [(0,80),(1,10),(3,544)]),.base (.forbidden [(1,10),(2,80),(3,544)]),.base (.forbidden [(0,72),(2,7),(3,544)]),.base (.forbidden [(1,72),(2,7),(3,544)]),.base (.forbidden [(0,320),(2,7),(3,544)]),.base (.forbidden [(1,320),(2,7),(3,544)]),.base (.forbidden [(0,20),(1,72),(3,544)]),.base (.forbidden [(0,72),(2,20),(3,544)]),.base (.forbidden [(1,72),(2,20),(3,544)])]
private theorem ok552 : sourceBatch canon pool i pins db 552 t552=true := by decide +kernel
theorem src564 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 564 := sourceExtend h (src552 h) ok552
private def t564 : Array Src := #[.base (.forbidden [(0,160),(1,516),(2,258)]),.base (.forbidden [(0,160),(1,516),(3,258)]),.base (.forbidden [(1,516),(2,160),(3,258)]),.base (.forbidden [(0,144),(1,516),(3,10)]),.base (.forbidden [(1,516),(2,144),(3,10)]),.base (.forbidden [(0,80),(1,516),(3,10)]),.base (.forbidden [(1,516),(2,80),(3,10)]),.base (.forbidden [(0,514),(1,80),(3,12)]),.base (.forbidden [(0,514),(2,80),(3,12)]),.base (.forbidden [(0,514),(1,40),(2,20)]),.base (.forbidden [(0,514),(1,40),(3,20)]),.base (.forbidden [(0,20),(1,34),(2,520)])]
private theorem ok564 : sourceBatch canon pool i pins db 564 t564=true := by decide +kernel
theorem src576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 576 := sourceExtend h (src564 h) ok564
private def t576 : Array Src := #[.base (.forbidden [(1,34),(2,520),(3,20)]),.base (.forbidden [(0,288),(2,7),(3,136)]),.base (.forbidden [(0,80),(1,34),(2,520)]),.base (.forbidden [(1,34),(2,520),(3,80)]),.base (.forbidden [(0,80),(2,288),(3,136)]),.base (.forbidden [(1,80),(2,288),(3,136)]),.base (.forbidden [(0,288),(2,80),(3,136)]),.base (.forbidden [(1,288),(2,80),(3,136)]),.base (.forbidden [(0,192),(2,520),(3,7)]),.base (.forbidden [(1,192),(2,520),(3,7)]),.base (.forbidden [(0,12),(1,18),(3,544)]),.base (.forbidden [(0,12),(2,18),(3,544)])]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src588 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 588 := sourceExtend h (src576 h) ok576
private def t588 : Array Src := #[.base (.forbidden [(0,385),(1,18),(3,544)]),.base (.forbidden [(1,18),(2,385),(3,544)]),.base (.forbidden [(0,385),(2,18),(3,544)]),.base (.forbidden [(1,385),(2,18),(3,544)]),.base (.forbidden [(0,12),(1,385),(3,544)]),.base (.forbidden [(0,12),(2,385),(3,544)]),.base (.forbidden [(0,36),(1,130),(3,320)]),.base (.forbidden [(0,36),(1,320),(3,130)]),.base (.forbidden [(0,320),(1,130),(2,36)]),.base (.forbidden [(1,320),(2,36),(3,130)]),.base (.forbidden [(0,36),(1,18),(2,520)]),.base (.forbidden [(0,36),(2,520),(3,18)])]
private theorem ok588 : sourceBatch canon pool i pins db 588 t588=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src588 h) ok588
end FQPencilPin1
