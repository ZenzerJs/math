import FQSixPin12Src10

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin12
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t704 : Array Src := #[.base (.forbidden [(0,528),(1,260),(3,192)]),.base (.forbidden [(0,528),(2,260),(3,192)]),.base (.forbidden [(0,192),(1,544),(2,260)]),.base (.forbidden [(0,260),(1,544),(3,192)]),.base (.forbidden [(0,528),(1,192),(2,264)]),.base (.forbidden [(0,528),(1,264),(3,192)]),.base (.forbidden [(0,528),(2,264),(3,192)]),.base (.forbidden [(0,192),(1,544),(2,264)])]
private theorem ok704 : sourceBatch canon pool i pins db 704 t704=true := by decide +kernel
theorem src712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 712 := sourceExtend h (src704 h) ok704
private def t712 : Array Src := #[.base (.forbidden [(0,264),(1,544),(3,192)]),.base (.given (0,528)),.base (.given (1,544)),.base (.given (2,640)),.base (.given (3,768))]
private theorem ok712 : sourceBatch canon pool i pins db 712 t712=true := by decide +kernel
theorem src717 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 717 := sourceExtend h (src712 h) ok712
end FQSixPin12
