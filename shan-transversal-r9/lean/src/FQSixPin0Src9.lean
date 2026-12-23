import FQSixPin0Src8

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t576 : Array Src := #[.base (.forbidden [(0,192),(2,258),(3,520)]),.base (.forbidden [(0,258),(1,192),(3,520)]),.base (.forbidden [(0,258),(2,192),(3,520)]),.base (.forbidden [(0,513),(1,192),(3,260)]),.base (.forbidden [(0,513),(2,192),(3,260)]),.base (.forbidden [(0,513),(1,260),(3,192)]),.base (.forbidden [(0,192),(1,260),(3,520)]),.base (.forbidden [(0,260),(1,192),(3,520)])]
private theorem ok576 : sourceBatch canon pool i pins db 576 t576=true := by decide +kernel
theorem src584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 584 := sourceExtend h (src576 h) ok576
private def t584 : Array Src := #[.base (.forbidden [(0,260),(2,192),(3,520)]),.base (.forbidden [(0,192),(1,514),(2,264)]),.base (.forbidden [(0,264),(1,514),(2,192)]),.base (.forbidden [(1,514),(2,264),(3,192)]),.base (.forbidden [(0,192),(1,264),(2,516)]),.base (.forbidden [(0,264),(1,192),(2,516)]),.base (.forbidden [(1,264),(2,516),(3,192)]),.base (.forbidden [(0,513),(1,192),(2,272)])]
private theorem ok584 : sourceBatch canon pool i pins db 584 t584=true := by decide +kernel
theorem src592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 592 := sourceExtend h (src584 h) ok584
private def t592 : Array Src := #[.base (.forbidden [(0,513),(1,192),(3,272)]),.base (.forbidden [(0,513),(1,272),(2,192)]),.base (.forbidden [(0,513),(1,272),(3,192)]),.base (.forbidden [(0,192),(1,514),(2,272)]),.base (.forbidden [(0,192),(1,514),(3,272)]),.base (.forbidden [(0,272),(1,514),(2,192)]),.base (.forbidden [(0,272),(1,514),(3,192)]),.base (.forbidden [(0,192),(1,272),(2,516)])]
private theorem ok592 : sourceBatch canon pool i pins db 592 t592=true := by decide +kernel
theorem src600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 600 := sourceExtend h (src592 h) ok592
private def t600 : Array Src := #[.base (.forbidden [(0,272),(1,192),(2,516)]),.base (.forbidden [(0,513),(1,192),(2,288)]),.base (.forbidden [(0,513),(1,192),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,192)]),.base (.forbidden [(0,513),(2,192),(3,288)]),.base (.forbidden [(0,513),(1,288),(3,192)]),.base (.forbidden [(0,513),(2,288),(3,192)]),.base (.forbidden [(0,192),(1,514),(2,288)])]
private theorem ok600 : sourceBatch canon pool i pins db 600 t600=true := by decide +kernel
theorem src608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 608 := sourceExtend h (src600 h) ok600
private def t608 : Array Src := #[.base (.forbidden [(0,192),(1,514),(3,288)]),.base (.forbidden [(0,288),(1,514),(2,192)]),.base (.forbidden [(0,288),(1,514),(3,192)]),.base (.forbidden [(0,192),(1,288),(2,516)]),.base (.forbidden [(0,288),(1,192),(2,516)]),.base (.given (0,513)),.base (.given (1,514)),.base (.given (2,516))]
private theorem ok608 : sourceBatch canon pool i pins db 608 t608=true := by decide +kernel
theorem src616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 616 := sourceExtend h (src608 h) ok608
private def t616 : Array Src := #[.base (.given (3,520))]
private theorem ok616 : sourceBatch canon pool i pins db 616 t616=true := by decide +kernel
theorem src617 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 617 := sourceExtend h (src616 h) ok616
end FQSixPin0
