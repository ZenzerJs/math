import FQSixPin10Src11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t768 : Array Src := #[.base (.forbidden [(0,513),(1,160),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,160)]),.base (.forbidden [(0,513),(2,320),(3,160)]),.base (.forbidden [(0,192),(1,528),(2,257)]),.base (.forbidden [(1,528),(2,257),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,258)]),.base (.forbidden [(0,513),(1,258),(3,192)]),.base (.forbidden [(0,513),(2,258),(3,192)])]
private theorem ok768 : sourceBatch canon pool i pins db 768 t768=true := by decide +kernel
theorem src776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 776 := sourceExtend h (src768 h) ok768
private def t776 : Array Src := #[.base (.forbidden [(0,192),(1,528),(2,258)]),.base (.forbidden [(0,258),(1,528),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,260)]),.base (.forbidden [(0,513),(1,260),(3,192)]),.base (.forbidden [(0,513),(2,260),(3,192)]),.base (.forbidden [(0,192),(1,528),(2,260)]),.base (.forbidden [(0,260),(1,528),(3,192)]),.base (.forbidden [(0,192),(1,528),(2,264)])]
private theorem ok776 : sourceBatch canon pool i pins db 776 t776=true := by decide +kernel
theorem src784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 784 := sourceExtend h (src776 h) ok776
private def t784 : Array Src := #[.base (.forbidden [(0,264),(1,528),(3,192)]),.base (.forbidden [(1,528),(2,264),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,272)]),.base (.forbidden [(0,513),(2,272),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,288)]),.base (.forbidden [(0,513),(1,288),(3,192)]),.base (.forbidden [(0,513),(2,288),(3,192)]),.base (.given (0,513))]
private theorem ok784 : sourceBatch canon pool i pins db 784 t784=true := by decide +kernel
theorem src792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 792 := sourceExtend h (src784 h) ok784
private def t792 : Array Src := #[.base (.given (1,528)),.base (.given (2,640)),.base (.given (3,768))]
private theorem ok792 : sourceBatch canon pool i pins db 792 t792=true := by decide +kernel
theorem src795 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 795 := sourceExtend h (src792 h) ok792
end FQSixPin10
