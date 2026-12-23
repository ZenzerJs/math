import FQSixPin9Src7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin9
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t512 : Array Src := #[.base (.forbidden [(0,513),(2,384),(3,80)]),.base (.forbidden [(0,96),(2,129),(3,258)]),.base (.forbidden [(0,258),(2,129),(3,96)]),.base (.forbidden [(0,513),(1,96),(2,130)]),.base (.forbidden [(0,513),(1,130),(3,96)]),.base (.forbidden [(0,513),(2,130),(3,96)]),.base (.forbidden [(0,96),(2,132),(3,264)]),.base (.forbidden [(1,96),(2,132),(3,264)])]
private theorem ok512 : sourceBatch canon pool i pins db 512 t512=true := by decide +kernel
theorem src520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 520 := sourceExtend h (src512 h) ok512
private def t520 : Array Src := #[.base (.forbidden [(1,264),(2,132),(3,96)]),.base (.forbidden [(0,96),(2,136),(3,260)]),.base (.forbidden [(1,96),(2,136),(3,260)]),.base (.forbidden [(0,96),(1,257),(3,640)]),.base (.forbidden [(1,96),(2,257),(3,640)]),.base (.forbidden [(0,513),(1,96),(2,258)]),.base (.forbidden [(0,513),(1,96),(3,258)]),.base (.forbidden [(0,513),(1,258),(3,96)])]
private theorem ok520 : sourceBatch canon pool i pins db 520 t520=true := by decide +kernel
theorem src528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 528 := sourceExtend h (src520 h) ok520
private def t528 : Array Src := #[.base (.forbidden [(0,513),(2,258),(3,96)]),.base (.forbidden [(0,96),(1,258),(3,640)]),.base (.forbidden [(0,96),(2,258),(3,640)]),.base (.forbidden [(0,96),(1,260),(3,640)]),.base (.forbidden [(0,96),(2,260),(3,640)]),.base (.forbidden [(0,260),(1,96),(3,640)]),.base (.forbidden [(1,96),(2,260),(3,640)]),.base (.forbidden [(0,96),(1,264),(3,640)])]
private theorem ok528 : sourceBatch canon pool i pins db 528 t528=true := by decide +kernel
theorem src536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 536 := sourceExtend h (src528 h) ok528
private def t536 : Array Src := #[.base (.forbidden [(0,96),(2,264),(3,640)]),.base (.forbidden [(1,96),(2,264),(3,640)]),.base (.forbidden [(0,513),(1,96),(2,384)]),.base (.forbidden [(0,513),(1,384),(3,96)]),.base (.forbidden [(0,513),(2,384),(3,96)]),.base (.forbidden [(0,258),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,258)]),.base (.forbidden [(0,260),(1,528),(2,129)])]
private theorem ok536 : sourceBatch canon pool i pins db 536 t536=true := by decide +kernel
theorem src544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 544 := sourceExtend h (src536 h) ok536
private def t544 : Array Src := #[.base (.forbidden [(1,528),(2,129),(3,260)]),.base (.forbidden [(0,264),(1,528),(2,129)]),.base (.forbidden [(1,528),(2,129),(3,264)]),.base (.forbidden [(0,264),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,264)]),.base (.forbidden [(0,272),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,272)]),.base (.forbidden [(0,288),(1,528),(2,129)])]
private theorem ok544 : sourceBatch canon pool i pins db 544 t544=true := by decide +kernel
theorem src552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 552 := sourceExtend h (src544 h) ok544
private def t552 : Array Src := #[.base (.forbidden [(1,528),(2,129),(3,288)]),.base (.forbidden [(0,320),(1,528),(2,129)]),.base (.forbidden [(1,528),(2,129),(3,320)]),.base (.forbidden [(0,320),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,320)]),.base (.forbidden [(0,130),(2,544),(3,257)]),.base (.forbidden [(1,130),(2,544),(3,257)]),.base (.forbidden [(0,130),(1,528),(3,260)])]
private theorem ok552 : sourceBatch canon pool i pins db 552 t552=true := by decide +kernel
theorem src560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 560 := sourceExtend h (src552 h) ok552
private def t560 : Array Src := #[.base (.forbidden [(0,260),(1,528),(2,130)]),.base (.forbidden [(1,528),(2,130),(3,260)]),.base (.forbidden [(0,260),(1,130),(2,544)]),.base (.forbidden [(1,130),(2,544),(3,260)]),.base (.forbidden [(0,130),(1,528),(2,264)]),.base (.forbidden [(0,130),(1,528),(3,264)]),.base (.forbidden [(0,264),(1,528),(2,130)]),.base (.forbidden [(1,528),(2,130),(3,264)])]
private theorem ok560 : sourceBatch canon pool i pins db 560 t560=true := by decide +kernel
theorem src568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 568 := sourceExtend h (src560 h) ok560
private def t568 : Array Src := #[.base (.forbidden [(0,130),(2,544),(3,272)]),.base (.forbidden [(1,130),(2,544),(3,272)]),.base (.forbidden [(0,513),(1,130),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,130)]),.base (.forbidden [(0,513),(2,130),(3,288)]),.base (.forbidden [(0,130),(1,528),(3,288)]),.base (.forbidden [(0,288),(1,528),(2,130)]),.base (.forbidden [(0,513),(1,130),(2,320)])]
private theorem ok568 : sourceBatch canon pool i pins db 568 t568=true := by decide +kernel
theorem src576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 576 := sourceExtend h (src568 h) ok568
end FQSixPin9
