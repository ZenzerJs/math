import FQSixPin9Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin9
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,70),(1,384),(2,544)]),.base (.forbidden [(0,384),(1,70),(2,544)]),.base (.forbidden [(0,272),(1,73),(2,130)]),.base (.forbidden [(1,528),(2,130),(3,73)]),.base (.forbidden [(0,130),(1,73),(2,544)]),.base (.forbidden [(1,130),(2,544),(3,73)]),.base (.forbidden [(0,132),(1,73),(2,544)]),.base (.forbidden [(0,160),(2,73),(3,272)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,160),(1,528),(2,73)]),.base (.forbidden [(0,258),(1,528),(2,73)]),.base (.forbidden [(1,528),(2,73),(3,258)]),.base (.forbidden [(0,258),(1,528),(3,73)]),.base (.forbidden [(1,528),(2,258),(3,73)]),.base (.forbidden [(0,258),(1,73),(2,544)]),.base (.forbidden [(1,73),(2,544),(3,258)]),.base (.forbidden [(1,258),(2,544),(3,73)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(1,73),(2,258),(3,640)]),.base (.forbidden [(1,258),(2,73),(3,640)]),.base (.forbidden [(0,260),(1,528),(2,73)]),.base (.forbidden [(1,528),(2,73),(3,260)]),.base (.forbidden [(0,260),(1,528),(3,73)]),.base (.forbidden [(1,528),(2,260),(3,73)]),.base (.forbidden [(0,260),(1,73),(2,544)]),.base (.forbidden [(1,73),(2,544),(3,260)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(1,73),(2,260),(3,640)]),.base (.forbidden [(0,272),(1,73),(2,544)]),.base (.forbidden [(1,73),(2,544),(3,272)]),.base (.forbidden [(0,272),(2,73),(3,640)]),.base (.forbidden [(1,528),(2,73),(3,288)]),.base (.forbidden [(0,288),(1,73),(3,640)]),.base (.forbidden [(1,288),(2,73),(3,640)]),.base (.forbidden [(0,384),(1,528),(2,73)])]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.forbidden [(0,384),(1,528),(3,73)]),.base (.forbidden [(1,528),(2,384),(3,73)]),.base (.forbidden [(0,384),(1,73),(2,544)]),.base (.forbidden [(1,384),(2,544),(3,73)]),.base (.forbidden [(0,80),(1,130),(3,264)]),.base (.forbidden [(1,130),(2,80),(3,264)]),.base (.forbidden [(1,264),(2,130),(3,80)]),.base (.forbidden [(1,132),(2,80),(3,257)])]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.forbidden [(0,513),(1,132),(3,80)]),.base (.forbidden [(0,513),(2,132),(3,80)]),.base (.forbidden [(0,80),(1,136),(3,258)]),.base (.forbidden [(0,80),(1,258),(2,136)]),.base (.forbidden [(1,136),(2,80),(3,258)]),.base (.forbidden [(0,80),(1,257),(3,640)]),.base (.forbidden [(0,80),(2,257),(3,640)]),.base (.forbidden [(1,257),(2,80),(3,640)])]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 496 := sourceExtend h (src488 h) ok488
private def t496 : Array Src := #[.base (.forbidden [(0,80),(1,258),(3,640)]),.base (.forbidden [(0,80),(2,258),(3,640)]),.base (.forbidden [(0,258),(2,80),(3,640)]),.base (.forbidden [(1,258),(2,80),(3,640)]),.base (.forbidden [(0,513),(1,260),(2,80)]),.base (.forbidden [(0,513),(2,80),(3,260)]),.base (.forbidden [(0,513),(1,260),(3,80)]),.base (.forbidden [(0,513),(2,260),(3,80)])]
private theorem ok496 : sourceBatch canon pool i pins db 496 t496=true := by decide +kernel
theorem src504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 504 := sourceExtend h (src496 h) ok496
private def t504 : Array Src := #[.base (.forbidden [(0,80),(1,260),(3,640)]),.base (.forbidden [(0,260),(2,80),(3,640)]),.base (.forbidden [(0,80),(1,264),(3,640)]),.base (.forbidden [(0,80),(2,264),(3,640)]),.base (.forbidden [(0,264),(2,80),(3,640)]),.base (.forbidden [(1,264),(2,80),(3,640)]),.base (.forbidden [(0,513),(1,384),(2,80)]),.base (.forbidden [(0,513),(1,384),(3,80)])]
private theorem ok504 : sourceBatch canon pool i pins db 504 t504=true := by decide +kernel
theorem src512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 512 := sourceExtend h (src504 h) ok504
end FQSixPin9
