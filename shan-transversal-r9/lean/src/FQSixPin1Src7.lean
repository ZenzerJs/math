import FQSixPin1Src6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin1
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t448 : Array Src := #[.base (.forbidden [(0,192),(1,514),(2,272)]),.base (.forbidden [(0,272),(1,514),(2,192)]),.base (.forbidden [(0,192),(1,272),(2,516)]),.base (.forbidden [(0,272),(1,192),(2,516)]),.base (.forbidden [(0,513),(1,192),(2,288)]),.base (.forbidden [(0,513),(1,192),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,192)]),.base (.forbidden [(0,513),(2,192),(3,288)])]
private theorem ok448 : sourceBatch canon pool i pins db 448 t448=true := by decide +kernel
theorem src456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 456 := sourceExtend h (src448 h) ok448
private def t456 : Array Src := #[.base (.forbidden [(0,513),(1,288),(3,192)]),.base (.forbidden [(0,513),(2,288),(3,192)]),.base (.forbidden [(0,192),(1,514),(2,288)]),.base (.forbidden [(0,288),(1,514),(2,192)]),.base (.forbidden [(0,192),(1,288),(2,516)]),.base (.forbidden [(0,288),(1,192),(2,516)]),.base (.given (0,513)),.base (.given (1,514))]
private theorem ok456 : sourceBatch canon pool i pins db 456 t456=true := by decide +kernel
theorem src464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 464 := sourceExtend h (src456 h) ok456
private def t464 : Array Src := #[.base (.given (2,516)),.base (.given (3,528))]
private theorem ok464 : sourceBatch canon pool i pins db 464 t464=true := by decide +kernel
theorem src466 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 466 := sourceExtend h (src464 h) ok464
end FQSixPin1
