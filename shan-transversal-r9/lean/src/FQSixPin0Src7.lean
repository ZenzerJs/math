import FQSixPin0Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,513),(1,132),(3,320)]),.base (.forbidden [(0,513),(1,320),(3,132)]),.base (.forbidden [(0,513),(2,320),(3,132)]),.base (.forbidden [(0,132),(1,320),(3,520)]),.base (.forbidden [(0,132),(2,320),(3,520)]),.base (.forbidden [(0,320),(1,132),(3,520)]),.base (.forbidden [(0,513),(1,136),(2,272)]),.base (.forbidden [(0,513),(1,136),(3,272)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,513),(1,272),(2,136)]),.base (.forbidden [(0,136),(1,514),(2,272)]),.base (.forbidden [(0,136),(1,514),(3,272)]),.base (.forbidden [(0,272),(1,514),(2,136)]),.base (.forbidden [(0,513),(1,136),(2,288)]),.base (.forbidden [(0,513),(1,288),(2,136)]),.base (.forbidden [(0,513),(2,136),(3,288)]),.base (.forbidden [(0,136),(1,288),(2,516)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(0,136),(2,516),(3,288)]),.base (.forbidden [(0,288),(1,136),(2,516)]),.base (.forbidden [(0,136),(1,514),(2,320)]),.base (.forbidden [(0,320),(1,514),(2,136)]),.base (.forbidden [(1,514),(2,136),(3,320)]),.base (.forbidden [(0,136),(1,320),(2,516)]),.base (.forbidden [(0,320),(1,136),(2,516)]),.base (.forbidden [(1,136),(2,516),(3,320)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(0,144),(2,516),(3,257)]),.base (.forbidden [(1,144),(2,516),(3,257)]),.base (.forbidden [(1,257),(2,516),(3,144)]),.base (.forbidden [(0,144),(2,257),(3,520)]),.base (.forbidden [(1,144),(2,257),(3,520)]),.base (.forbidden [(1,257),(2,144),(3,520)]),.base (.forbidden [(0,144),(2,516),(3,258)]),.base (.forbidden [(1,144),(2,516),(3,258)])]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.forbidden [(0,258),(2,516),(3,144)]),.base (.forbidden [(0,144),(2,258),(3,520)]),.base (.forbidden [(1,144),(2,258),(3,520)]),.base (.forbidden [(0,513),(1,144),(3,260)]),.base (.forbidden [(0,513),(1,260),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,260)]),.base (.forbidden [(0,513),(1,260),(3,144)]),.base (.forbidden [(0,144),(1,514),(3,260)])]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.forbidden [(0,260),(1,514),(3,144)]),.base (.forbidden [(0,513),(1,144),(2,264)]),.base (.forbidden [(0,513),(1,264),(2,144)]),.base (.forbidden [(0,513),(1,264),(3,144)]),.base (.forbidden [(0,513),(2,264),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,264)]),.base (.forbidden [(0,264),(1,514),(3,144)]),.base (.forbidden [(0,513),(1,144),(2,288)])]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 496 := sourceExtend h (src488 h) ok488
private def t496 : Array Src := #[.base (.forbidden [(0,513),(1,144),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,288)]),.base (.forbidden [(0,513),(1,288),(3,144)]),.base (.forbidden [(0,513),(2,288),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,288)]),.base (.forbidden [(0,144),(1,514),(3,288)]),.base (.forbidden [(0,288),(1,514),(2,144)])]
private theorem ok496 : sourceBatch canon pool i pins db 496 t496=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src496 h) ok496
private def t504 : Array Src := #[.base (.forbidden [(0,288),(1,514),(3,144)]),.base (.forbidden [(0,513),(1,144),(2,320)]),.base (.forbidden [(0,513),(1,144),(3,320)]),.base (.forbidden [(0,513),(1,320),(2,144)]),.base (.forbidden [(0,513),(2,144),(3,320)]),.base (.forbidden [(0,513),(1,320),(3,144)]),.base (.forbidden [(0,513),(2,320),(3,144)]),.base (.forbidden [(0,144),(1,514),(2,320)])]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 512 := sourceExtend h (src504 h) ok504
end FQSixPin0
