import FQPencilPin4Src5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQPencilPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t600 : Array Src := #[.base (.twoTriples 1 3 25 385),.base (.twoTriples 1 3 97 7),.base (.twoTriples 1 3 97 385),.base (.twoTriples 1 3 385 7),.base (.twoTriples 1 3 385 97),.base (.sameBlock 2 3 18),.base (.sameBlock 2 3 34),.base (.sameBlock 2 3 48),.base (.sameBlock 2 3 66),.base (.sameBlock 2 3 80),.base (.sameBlock 2 3 97),.base (.sameBlock 2 3 130)]
private theorem ok600 : sourceBatch canon pool i pins db 600 t600=true := by decide +kernel
theorem src612 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 612 := sourceExtend h (src600 h) ok600
private def t612 : Array Src := #[.base (.sameBlock 2 3 144),.base (.sameBlock 2 3 160),.base (.sameBlock 2 3 192),.base (.sameBlock 2 3 258),.base (.sameBlock 2 3 272),.base (.sameBlock 2 3 288),.base (.sameBlock 2 3 320),.base (.sameBlock 2 3 516),.base (.twoTriples 2 3 25 7),.base (.twoTriples 2 3 25 97),.base (.twoTriples 2 3 25 385),.base (.twoTriples 2 3 97 7)]
private theorem ok612 : sourceBatch canon pool i pins db 612 t612=true := by decide +kernel
theorem src624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 624 := sourceExtend h (src612 h) ok612
private def t624 : Array Src := #[.base (.twoTriples 2 3 97 385),.base (.twoTriples 2 3 385 7),.base (.twoTriples 2 3 385 97),.base (.forbidden [(0,80),(1,264),(3,160)]),.base (.forbidden [(0,80),(2,264),(3,160)]),.base (.forbidden [(0,264),(1,80),(3,160)]),.base (.forbidden [(1,80),(2,264),(3,160)]),.base (.forbidden [(0,264),(2,80),(3,160)]),.base (.forbidden [(1,264),(2,80),(3,160)]),.base (.forbidden [(0,160),(1,264),(3,80)]),.base (.forbidden [(0,160),(2,264),(3,80)]),.base (.forbidden [(0,264),(1,160),(3,80)])]
private theorem ok624 : sourceBatch canon pool i pins db 624 t624=true := by decide +kernel
theorem src636 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 636 := sourceExtend h (src624 h) ok624
private def t636 : Array Src := #[.base (.forbidden [(1,160),(2,264),(3,80)]),.base (.forbidden [(0,264),(2,160),(3,80)]),.base (.forbidden [(0,160),(1,264),(3,7)]),.base (.forbidden [(0,160),(2,264),(3,7)]),.base (.forbidden [(0,264),(1,160),(3,7)]),.base (.forbidden [(1,160),(2,264),(3,7)]),.base (.forbidden [(0,264),(2,160),(3,7)]),.base (.forbidden [(1,264),(2,160),(3,7)]),.base (.forbidden [(0,192),(1,264),(3,7)]),.base (.forbidden [(0,192),(2,264),(3,7)]),.base (.forbidden [(0,264),(1,192),(3,7)]),.base (.forbidden [(0,264),(2,192),(3,7)])]
private theorem ok636 : sourceBatch canon pool i pins db 636 t636=true := by decide +kernel
theorem src648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 648 := sourceExtend h (src636 h) ok636
private def t648 : Array Src := #[.base (.forbidden [(1,264),(2,192),(3,7)]),.base (.forbidden [(0,80),(1,160),(3,520)]),.base (.forbidden [(0,80),(2,160),(3,520)]),.base (.forbidden [(0,160),(1,80),(3,520)]),.base (.forbidden [(1,80),(2,160),(3,520)]),.base (.forbidden [(0,160),(2,80),(3,520)]),.base (.forbidden [(1,160),(2,80),(3,520)]),.base (.forbidden [(0,80),(1,288),(3,520)]),.base (.forbidden [(0,80),(2,288),(3,520)]),.base (.forbidden [(0,288),(1,80),(3,520)]),.base (.forbidden [(1,80),(2,288),(3,520)]),.base (.forbidden [(0,288),(2,80),(3,520)])]
private theorem ok648 : sourceBatch canon pool i pins db 648 t648=true := by decide +kernel
theorem src660 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 660 := sourceExtend h (src648 h) ok648
private def t660 : Array Src := #[.base (.forbidden [(1,288),(2,80),(3,520)]),.base (.forbidden [(0,40),(1,144),(3,320)]),.base (.forbidden [(0,40),(2,144),(3,320)]),.base (.forbidden [(0,40),(1,320),(3,144)]),.base (.forbidden [(0,40),(2,320),(3,144)]),.base (.forbidden [(0,144),(1,40),(3,320)]),.base (.forbidden [(1,40),(2,144),(3,320)]),.base (.forbidden [(0,320),(1,40),(3,144)]),.base (.forbidden [(1,40),(2,320),(3,144)]),.base (.forbidden [(0,144),(2,40),(3,320)]),.base (.forbidden [(1,144),(2,40),(3,320)]),.base (.forbidden [(0,320),(2,40),(3,144)])]
private theorem ok660 : sourceBatch canon pool i pins db 660 t660=true := by decide +kernel
theorem src672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 672 := sourceExtend h (src660 h) ok660
private def t672 : Array Src := #[.base (.forbidden [(1,320),(2,40),(3,144)]),.base (.forbidden [(0,160),(2,516),(3,258)]),.base (.forbidden [(0,258),(1,160),(2,516)]),.base (.forbidden [(1,160),(2,516),(3,258)]),.base (.forbidden [(0,258),(2,516),(3,160)]),.base (.forbidden [(0,10),(1,144),(2,516)]),.base (.forbidden [(0,10),(2,516),(3,144)]),.base (.forbidden [(0,72),(1,160),(3,7)]),.base (.forbidden [(0,72),(2,160),(3,7)]),.base (.forbidden [(0,160),(1,72),(3,7)]),.base (.forbidden [(1,72),(2,160),(3,7)]),.base (.forbidden [(0,160),(2,72),(3,7)])]
private theorem ok672 : sourceBatch canon pool i pins db 672 t672=true := by decide +kernel
theorem src684 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 684 := sourceExtend h (src672 h) ok672
private def t684 : Array Src := #[.base (.forbidden [(1,160),(2,72),(3,7)]),.base (.forbidden [(0,10),(1,80),(2,516)]),.base (.forbidden [(0,10),(2,516),(3,80)]),.base (.forbidden [(0,72),(1,144),(3,7)]),.base (.forbidden [(0,72),(2,144),(3,7)]),.base (.forbidden [(0,144),(1,72),(3,7)]),.base (.forbidden [(1,72),(2,144),(3,7)]),.base (.forbidden [(0,12),(1,514),(2,80)]),.base (.forbidden [(0,12),(1,514),(3,80)]),.base (.forbidden [(0,20),(1,514),(2,40)]),.base (.forbidden [(0,40),(1,514),(3,20)]),.base (.forbidden [(1,514),(2,40),(3,20)])]
private theorem ok684 : sourceBatch canon pool i pins db 684 t684=true := by decide +kernel
theorem src696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 696 := sourceExtend h (src684 h) ok684
private def t696 : Array Src := #[.base (.forbidden [(0,20),(2,34),(3,520)]),.base (.forbidden [(0,34),(1,20),(3,520)]),.base (.forbidden [(1,20),(2,34),(3,520)]),.base (.forbidden [(0,136),(1,288),(3,7)]),.base (.forbidden [(0,136),(2,288),(3,7)]),.base (.forbidden [(0,288),(1,136),(3,7)]),.base (.forbidden [(0,288),(2,136),(3,7)]),.base (.forbidden [(0,34),(1,80),(3,520)]),.base (.forbidden [(0,34),(2,80),(3,520)]),.base (.forbidden [(0,80),(2,34),(3,520)]),.base (.forbidden [(1,80),(2,34),(3,520)]),.base (.forbidden [(0,80),(1,136),(3,288)])]
private theorem ok696 : sourceBatch canon pool i pins db 696 t696=true := by decide +kernel
theorem src708 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 708 := sourceExtend h (src696 h) ok696
end FQPencilPin4
