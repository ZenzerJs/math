import FQSixPin6Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin6
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,80),(1,514),(2,384)]),.base (.forbidden [(0,384),(1,514),(2,80)]),.base (.forbidden [(0,384),(1,514),(3,80)]),.base (.forbidden [(0,258),(1,129),(3,96)]),.base (.forbidden [(0,96),(1,514),(2,129)]),.base (.forbidden [(1,514),(2,129),(3,96)]),.base (.forbidden [(0,513),(2,130),(3,96)]),.base (.forbidden [(0,132),(1,96),(2,264)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,132),(1,264),(3,96)]),.base (.forbidden [(0,132),(2,264),(3,96)]),.base (.forbidden [(1,132),(2,264),(3,96)]),.base (.forbidden [(0,96),(2,136),(3,260)]),.base (.forbidden [(0,136),(1,96),(2,260)]),.base (.forbidden [(0,260),(1,96),(2,136)]),.base (.forbidden [(0,136),(2,260),(3,96)]),.base (.forbidden [(0,260),(1,136),(3,96)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(1,136),(2,260),(3,96)]),.base (.forbidden [(0,96),(1,514),(2,257)]),.base (.forbidden [(1,514),(2,257),(3,96)]),.base (.forbidden [(0,96),(1,257),(3,640)]),.base (.forbidden [(1,96),(2,257),(3,640)]),.base (.forbidden [(0,513),(1,96),(2,258)]),.base (.forbidden [(0,513),(1,96),(3,258)]),.base (.forbidden [(0,513),(2,258),(3,96)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(0,96),(2,258),(3,640)]),.base (.forbidden [(0,96),(1,260),(3,640)]),.base (.forbidden [(0,96),(2,260),(3,640)]),.base (.forbidden [(1,96),(2,260),(3,640)]),.base (.forbidden [(0,96),(1,264),(3,640)]),.base (.forbidden [(0,96),(2,264),(3,640)]),.base (.forbidden [(1,96),(2,264),(3,640)]),.base (.forbidden [(0,513),(1,96),(2,384)])]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.forbidden [(0,513),(1,384),(3,96)]),.base (.forbidden [(0,513),(2,384),(3,96)]),.base (.forbidden [(0,96),(1,514),(2,384)]),.base (.forbidden [(0,384),(1,514),(3,96)]),.base (.forbidden [(1,129),(2,544),(3,258)]),.base (.forbidden [(0,264),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,264)]),.base (.forbidden [(0,272),(1,129),(2,544)])]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.forbidden [(1,129),(2,544),(3,272)]),.base (.forbidden [(0,288),(1,514),(2,129)]),.base (.forbidden [(1,514),(2,129),(3,288)]),.base (.forbidden [(0,320),(1,514),(2,129)]),.base (.forbidden [(1,514),(2,129),(3,320)]),.base (.forbidden [(0,320),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,320)]),.base (.forbidden [(0,130),(1,257),(2,544)])]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 496 := sourceExtend h (src488 h) ok488
private def t496 : Array Src := #[.base (.forbidden [(0,130),(2,544),(3,257)]),.base (.forbidden [(0,130),(1,260),(2,544)]),.base (.forbidden [(0,130),(2,544),(3,260)]),.base (.forbidden [(0,130),(1,272),(2,544)]),.base (.forbidden [(0,130),(2,544),(3,272)]),.base (.forbidden [(0,513),(1,288),(2,130)]),.base (.forbidden [(0,513),(2,130),(3,288)]),.base (.forbidden [(0,513),(2,130),(3,320)])]
private theorem ok496 : sourceBatch canon pool i pins db 496 t496=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src496 h) ok496
private def t504 : Array Src := #[.base (.forbidden [(0,130),(1,320),(2,544)]),.base (.forbidden [(0,130),(2,544),(3,320)]),.base (.forbidden [(0,132),(2,544),(3,258)]),.base (.forbidden [(1,132),(2,544),(3,258)]),.base (.forbidden [(0,132),(1,264),(2,544)]),.base (.forbidden [(0,132),(2,544),(3,264)]),.base (.forbidden [(1,132),(2,544),(3,264)]),.base (.forbidden [(0,513),(1,132),(2,272)])]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 512 := sourceExtend h (src504 h) ok504
end FQSixPin6
