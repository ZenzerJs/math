import FQSixPin8Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin8
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,513),(2,320),(3,160)]),.base (.forbidden [(0,192),(1,528),(3,257)]),.base (.forbidden [(1,528),(2,192),(3,257)]),.base (.forbidden [(1,192),(2,544),(3,257)]),.base (.forbidden [(0,513),(1,192),(2,258)]),.base (.forbidden [(0,513),(1,192),(3,258)]),.base (.forbidden [(0,513),(2,192),(3,258)]),.base (.forbidden [(0,192),(1,528),(2,258)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,192),(1,528),(3,258)]),.base (.forbidden [(0,258),(1,528),(2,192)]),.base (.forbidden [(0,258),(1,192),(2,544)]),.base (.forbidden [(0,513),(1,192),(2,260)]),.base (.forbidden [(0,513),(1,192),(3,260)]),.base (.forbidden [(0,513),(2,192),(3,260)]),.base (.forbidden [(0,192),(1,528),(3,260)]),.base (.forbidden [(0,260),(1,528),(2,192)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(0,260),(1,192),(2,544)]),.base (.forbidden [(0,192),(1,528),(3,264)]),.base (.forbidden [(0,264),(1,528),(2,192)]),.base (.forbidden [(1,528),(2,192),(3,264)]),.base (.forbidden [(0,264),(1,192),(2,544)]),.base (.forbidden [(1,192),(2,544),(3,264)]),.base (.forbidden [(0,513),(1,192),(2,272)]),.base (.forbidden [(0,513),(1,192),(3,272)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(0,513),(1,192),(3,288)]),.base (.forbidden [(0,513),(2,192),(3,288)]),.base (.given (0,513)),.base (.given (1,528)),.base (.given (2,544)),.base (.given (3,576))]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src478 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 478 := sourceExtend h (src472 h) ok472
end FQSixPin8
