import FQSixPin3Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin3
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(1,257),(2,192),(3,544)]),.base (.forbidden [(0,513),(1,192),(2,258)]),.base (.forbidden [(0,513),(2,192),(3,258)]),.base (.forbidden [(0,513),(2,258),(3,192)]),.base (.forbidden [(0,258),(1,192),(2,528)]),.base (.forbidden [(0,258),(2,528),(3,192)]),.base (.forbidden [(0,258),(2,192),(3,544)]),.base (.forbidden [(0,513),(1,192),(2,260)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,513),(1,192),(3,260)]),.base (.forbidden [(0,513),(1,260),(2,192)]),.base (.forbidden [(0,513),(2,192),(3,260)]),.base (.forbidden [(0,513),(1,260),(3,192)]),.base (.forbidden [(0,513),(2,260),(3,192)]),.base (.forbidden [(0,192),(1,260),(2,528)]),.base (.forbidden [(0,192),(2,528),(3,260)]),.base (.forbidden [(0,260),(1,192),(2,528)])]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.forbidden [(0,260),(2,528),(3,192)]),.base (.forbidden [(0,192),(2,260),(3,544)]),.base (.forbidden [(0,260),(2,192),(3,544)]),.base (.forbidden [(0,264),(1,514),(2,192)]),.base (.forbidden [(1,514),(2,192),(3,264)]),.base (.forbidden [(0,264),(1,514),(3,192)]),.base (.forbidden [(1,514),(2,264),(3,192)]),.base (.forbidden [(0,192),(1,264),(2,528)])]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 472 := sourceExtend h (src464 h) ok464
private def t472 : Array Src := #[.base (.forbidden [(0,264),(1,192),(2,528)]),.base (.forbidden [(1,264),(2,528),(3,192)]),.base (.forbidden [(1,192),(2,264),(3,544)]),.base (.forbidden [(1,264),(2,192),(3,544)]),.base (.forbidden [(0,513),(1,272),(2,192)]),.base (.forbidden [(0,513),(2,192),(3,272)]),.base (.forbidden [(0,513),(1,272),(3,192)]),.base (.forbidden [(0,272),(1,514),(2,192)])]
private theorem ok472 : sourceBatch canon pool i pins db 472 t472=true := by decide +kernel
theorem src480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 480 := sourceExtend h (src472 h) ok472
private def t480 : Array Src := #[.base (.forbidden [(0,272),(1,514),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,288)]),.base (.forbidden [(0,513),(1,288),(2,192)]),.base (.forbidden [(0,513),(1,288),(3,192)]),.base (.forbidden [(0,513),(2,288),(3,192)]),.base (.forbidden [(0,192),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(2,192)]),.base (.forbidden [(0,288),(1,514),(3,192)])]
private theorem ok480 : sourceBatch canon pool i pins db 480 t480=true := by decide +kernel
theorem src488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 488 := sourceExtend h (src480 h) ok480
private def t488 : Array Src := #[.base (.given (0,513)),.base (.given (1,514)),.base (.given (2,528)),.base (.given (3,544))]
private theorem ok488 : sourceBatch canon pool i pins db 488 t488=true := by decide +kernel
theorem src492 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 492 := sourceExtend h (src488 h) ok488
end FQSixPin3
