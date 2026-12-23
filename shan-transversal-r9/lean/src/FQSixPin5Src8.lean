import FQSixPin5Src7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t512 : Array Src := #[.base (.forbidden [(0,513),(1,144),(2,260)]),.base (.forbidden [(0,513),(1,144),(3,260)]),.base (.forbidden [(0,513),(1,260),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,260)]),.base (.forbidden [(0,513),(1,260),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,260)]),.base (.forbidden [(0,144),(1,514),(3,260)]),.base (.forbidden [(0,260),(1,514),(2,144)])]
private theorem ok512 : sourceBatch canon pool i pins db 512 t512=true := by decide +kernel
theorem src520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 520 := sourceExtend h (src512 h) ok512
private def t520 : Array Src := #[.base (.forbidden [(0,260),(1,514),(3,144)]),.base (.forbidden [(0,144),(1,260),(2,544)]),.base (.forbidden [(0,260),(1,144),(2,544)]),.base (.forbidden [(0,513),(1,144),(2,264)]),.base (.forbidden [(0,513),(1,144),(3,264)]),.base (.forbidden [(0,513),(1,264),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,264)]),.base (.forbidden [(0,513),(1,264),(3,144)])]
private theorem ok520 : sourceBatch canon pool i pins db 520 t520=true := by decide +kernel
theorem src528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 528 := sourceExtend h (src520 h) ok520
private def t528 : Array Src := #[.base (.forbidden [(0,144),(1,514),(2,264)]),.base (.forbidden [(0,144),(1,514),(3,264)]),.base (.forbidden [(0,264),(1,514),(2,144)]),.base (.forbidden [(0,264),(1,514),(3,144)]),.base (.forbidden [(0,144),(1,264),(2,544)]),.base (.forbidden [(0,264),(1,144),(2,544)]),.base (.forbidden [(0,513),(1,288),(2,144)]),.base (.forbidden [(0,513),(1,288),(3,144)])]
private theorem ok528 : sourceBatch canon pool i pins db 528 t528=true := by decide +kernel
theorem src536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 536 := sourceExtend h (src528 h) ok528
private def t536 : Array Src := #[.base (.forbidden [(0,144),(1,514),(3,288)]),.base (.forbidden [(0,288),(1,514),(2,144)]),.base (.forbidden [(0,288),(1,514),(3,144)]),.base (.forbidden [(0,513),(1,320),(2,144)]),.base (.forbidden [(0,513),(1,320),(3,144)]),.base (.forbidden [(0,513),(2,320),(3,144)]),.base (.forbidden [(0,320),(1,514),(2,144)]),.base (.forbidden [(0,320),(1,514),(3,144)])]
private theorem ok536 : sourceBatch canon pool i pins db 536 t536=true := by decide +kernel
theorem src544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 544 := sourceExtend h (src536 h) ok536
private def t544 : Array Src := #[.base (.forbidden [(0,160),(1,514),(3,257)]),.base (.forbidden [(1,514),(2,257),(3,160)]),.base (.forbidden [(1,160),(2,257),(3,576)]),.base (.forbidden [(0,513),(1,160),(2,258)]),.base (.forbidden [(0,513),(1,160),(3,258)]),.base (.forbidden [(0,513),(2,258),(3,160)]),.base (.forbidden [(0,160),(1,514),(3,260)]),.base (.forbidden [(0,260),(1,514),(3,160)])]
private theorem ok544 : sourceBatch canon pool i pins db 544 t544=true := by decide +kernel
theorem src552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 552 := sourceExtend h (src544 h) ok544
private def t552 : Array Src := #[.base (.forbidden [(1,514),(2,260),(3,160)]),.base (.forbidden [(0,160),(1,260),(3,576)]),.base (.forbidden [(0,260),(1,160),(3,576)]),.base (.forbidden [(1,160),(2,260),(3,576)]),.base (.forbidden [(0,513),(1,160),(2,264)]),.base (.forbidden [(0,513),(1,160),(3,264)]),.base (.forbidden [(0,513),(1,264),(3,160)]),.base (.forbidden [(0,513),(2,264),(3,160)])]
private theorem ok552 : sourceBatch canon pool i pins db 552 t552=true := by decide +kernel
theorem src560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 560 := sourceExtend h (src552 h) ok552
private def t560 : Array Src := #[.base (.forbidden [(0,160),(1,264),(3,576)]),.base (.forbidden [(0,264),(1,160),(3,576)]),.base (.forbidden [(0,513),(1,160),(2,272)]),.base (.forbidden [(0,513),(1,160),(3,272)]),.base (.forbidden [(0,513),(1,272),(3,160)]),.base (.forbidden [(0,513),(2,272),(3,160)]),.base (.forbidden [(0,160),(1,514),(2,272)]),.base (.forbidden [(0,160),(1,514),(3,272)])]
private theorem ok560 : sourceBatch canon pool i pins db 560 t560=true := by decide +kernel
theorem src568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 568 := sourceExtend h (src560 h) ok560
private def t568 : Array Src := #[.base (.forbidden [(0,272),(1,514),(3,160)]),.base (.forbidden [(0,513),(1,160),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,160)]),.base (.forbidden [(0,513),(2,320),(3,160)]),.base (.forbidden [(0,320),(1,514),(3,160)]),.base (.forbidden [(0,192),(1,514),(3,257)]),.base (.forbidden [(1,514),(2,192),(3,257)]),.base (.forbidden [(1,192),(2,544),(3,257)])]
private theorem ok568 : sourceBatch canon pool i pins db 568 t568=true := by decide +kernel
theorem src576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 576 := sourceExtend h (src568 h) ok568
end FQSixPin5
