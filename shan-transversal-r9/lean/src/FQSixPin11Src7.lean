import FQSixPin11Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin11
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,528),(1,192),(2,264)]),.base (.forbidden [(0,528),(1,192),(3,264)]),.base (.forbidden [(0,192),(1,544),(2,264)]),.base (.forbidden [(0,192),(1,544),(3,264)]),.base (.given (0,528)),.base (.given (1,544)),.base (.given (2,576)),.base (.given (3,640))]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
end FQSixPin11
