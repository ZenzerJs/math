import FQSixPin2Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,260),(1,514),(2,48)]),.base (.forbidden [(1,514),(2,48),(3,260)]),.base (.forbidden [(0,260),(1,514),(3,48)]),.base (.forbidden [(1,260),(2,48),(3,640)]),.base (.forbidden [(0,513),(1,48),(2,264)]),.base (.forbidden [(0,513),(1,48),(3,264)]),.base (.forbidden [(0,513),(1,264),(2,48)]),.base (.forbidden [(0,513),(2,48),(3,264)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,513),(1,264),(3,48)]),.base (.forbidden [(0,513),(2,264),(3,48)]),.base (.forbidden [(0,48),(1,264),(3,640)]),.base (.forbidden [(0,48),(2,264),(3,640)]),.base (.forbidden [(0,264),(1,48),(3,640)]),.base (.forbidden [(0,264),(2,48),(3,640)]),.base (.forbidden [(0,513),(1,48),(2,384)]),.base (.forbidden [(0,513),(1,384),(2,48)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(0,513),(1,384),(3,48)]),.base (.forbidden [(0,513),(2,384),(3,48)]),.base (.forbidden [(0,48),(1,514),(2,384)]),.base (.forbidden [(0,384),(1,514),(2,48)]),.base (.forbidden [(0,384),(1,514),(3,48)]),.base (.forbidden [(0,48),(1,384),(2,516)]),.base (.forbidden [(0,384),(1,48),(2,516)]),.base (.forbidden [(0,70),(2,129),(3,264)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(0,264),(2,129),(3,70)]),.base (.forbidden [(0,70),(2,136),(3,257)]),.base (.forbidden [(0,513),(2,136),(3,70)]),.base (.forbidden [(0,70),(2,144),(3,257)]),.base (.forbidden [(0,513),(1,144),(3,70)]),.base (.forbidden [(0,513),(2,144),(3,70)]),.base (.forbidden [(0,513),(1,160),(3,70)]),.base (.forbidden [(0,513),(2,160),(3,70)])]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.forbidden [(0,513),(1,264),(3,70)]),.base (.forbidden [(0,513),(2,264),(3,70)]),.base (.forbidden [(0,70),(1,264),(3,640)]),.base (.forbidden [(0,70),(2,264),(3,640)]),.base (.forbidden [(0,513),(1,272),(3,70)]),.base (.forbidden [(0,513),(2,272),(3,70)]),.base (.forbidden [(0,70),(2,272),(3,640)]),.base (.forbidden [(0,513),(1,288),(3,70)])]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.forbidden [(0,70),(2,288),(3,640)]),.base (.forbidden [(0,513),(1,384),(3,70)]),.base (.forbidden [(0,513),(2,384),(3,70)]),.base (.forbidden [(1,73),(2,130),(3,260)]),.base (.forbidden [(0,272),(1,73),(2,130)]),.base (.forbidden [(1,73),(2,130),(3,272)]),.base (.forbidden [(0,272),(2,130),(3,73)]),.base (.forbidden [(1,272),(2,130),(3,73)])]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 496 := sourceExtend h (src488 h) ok488
private def t496 : Array Src := #[.base (.forbidden [(0,288),(1,73),(2,130)]),.base (.forbidden [(0,272),(1,132),(3,73)]),.base (.forbidden [(0,132),(1,514),(2,73)]),.base (.forbidden [(0,132),(1,514),(3,73)]),.base (.forbidden [(0,144),(1,514),(2,73)]),.base (.forbidden [(1,514),(2,144),(3,73)]),.base (.forbidden [(0,144),(1,73),(2,516)]),.base (.forbidden [(1,144),(2,516),(3,73)])]
private theorem ok496 : sourceBatch canon pool i pins db 496 t496=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src496 h) ok496
private def t504 : Array Src := #[.base (.forbidden [(0,160),(1,514),(2,73)]),.base (.forbidden [(0,160),(1,73),(2,516)]),.base (.forbidden [(1,73),(2,516),(3,258)]),.base (.forbidden [(0,272),(1,514),(2,73)]),.base (.forbidden [(1,514),(2,73),(3,272)]),.base (.forbidden [(0,272),(1,514),(3,73)]),.base (.forbidden [(1,514),(2,272),(3,73)]),.base (.forbidden [(0,272),(1,73),(2,516)])]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 512 := sourceExtend h (src504 h) ok504
end FQSixPin2
