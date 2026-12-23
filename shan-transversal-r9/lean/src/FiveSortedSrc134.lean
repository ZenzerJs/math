import FiveSortedSrc133

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8576 : Array Src := #[.base (.forbidden [(3,192),(2,258),(0,544)]),.base (.forbidden [(3,192),(2,258),(1,544)]),.base (.forbidden [(1,192),(0,260),(2,513)]),.base (.forbidden [(1,192),(3,260),(0,513)]),.base (.forbidden [(1,192),(3,260),(2,513)]),.base (.forbidden [(2,192),(0,260),(1,513)]),.base (.forbidden [(2,192),(0,260),(3,513)]),.base (.forbidden [(2,192),(1,260),(0,513)])]
private theorem ok8576 : sourceBatch canon pool i pins db 8576 t8576=true := by decide +kernel
theorem src8584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8584 := sourceExtend h (src8576 h) ok8576
private def t8584 : Array Src := #[.base (.forbidden [(2,192),(1,260),(3,513)]),.base (.forbidden [(2,192),(3,260),(0,513)]),.base (.forbidden [(2,192),(3,260),(1,513)]),.base (.forbidden [(3,192),(0,260),(1,513)]),.base (.forbidden [(3,192),(0,260),(2,513)]),.base (.forbidden [(3,192),(1,260),(0,513)]),.base (.forbidden [(3,192),(1,260),(2,513)]),.base (.forbidden [(3,192),(2,260),(0,513)])]
private theorem ok8584 : sourceBatch canon pool i pins db 8584 t8584=true := by decide +kernel
theorem src8592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8592 := sourceExtend h (src8584 h) ok8584
private def t8592 : Array Src := #[.base (.forbidden [(3,192),(2,260),(1,513)]),.base (.forbidden [(1,192),(0,260),(2,514)]),.base (.forbidden [(1,192),(3,260),(0,514)]),.base (.forbidden [(1,192),(3,260),(2,514)]),.base (.forbidden [(2,192),(0,260),(1,514)]),.base (.forbidden [(2,192),(0,260),(3,514)]),.base (.forbidden [(2,192),(1,260),(0,514)]),.base (.forbidden [(2,192),(1,260),(3,514)])]
private theorem ok8592 : sourceBatch canon pool i pins db 8592 t8592=true := by decide +kernel
theorem src8600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8600 := sourceExtend h (src8592 h) ok8592
private def t8600 : Array Src := #[.base (.forbidden [(2,192),(3,260),(0,514)]),.base (.forbidden [(2,192),(3,260),(1,514)]),.base (.forbidden [(3,192),(0,260),(1,514)]),.base (.forbidden [(3,192),(0,260),(2,514)]),.base (.forbidden [(3,192),(1,260),(0,514)]),.base (.forbidden [(3,192),(1,260),(2,514)]),.base (.forbidden [(3,192),(2,260),(0,514)]),.base (.forbidden [(3,192),(2,260),(1,514)])]
private theorem ok8600 : sourceBatch canon pool i pins db 8600 t8600=true := by decide +kernel
theorem src8608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8608 := sourceExtend h (src8600 h) ok8600
private def t8608 : Array Src := #[.base (.forbidden [(1,192),(0,260),(2,520)]),.base (.forbidden [(1,192),(3,260),(0,520)]),.base (.forbidden [(1,192),(3,260),(2,520)]),.base (.forbidden [(2,192),(0,260),(1,520)]),.base (.forbidden [(2,192),(0,260),(3,520)]),.base (.forbidden [(2,192),(1,260),(0,520)]),.base (.forbidden [(2,192),(1,260),(3,520)]),.base (.forbidden [(2,192),(3,260),(0,520)])]
private theorem ok8608 : sourceBatch canon pool i pins db 8608 t8608=true := by decide +kernel
theorem src8616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8616 := sourceExtend h (src8608 h) ok8608
private def t8616 : Array Src := #[.base (.forbidden [(2,192),(3,260),(1,520)]),.base (.forbidden [(3,192),(0,260),(1,520)]),.base (.forbidden [(3,192),(0,260),(2,520)]),.base (.forbidden [(3,192),(1,260),(0,520)]),.base (.forbidden [(3,192),(1,260),(2,520)]),.base (.forbidden [(3,192),(2,260),(0,520)]),.base (.forbidden [(3,192),(2,260),(1,520)]),.base (.forbidden [(1,192),(0,260),(2,528)])]
private theorem ok8616 : sourceBatch canon pool i pins db 8616 t8616=true := by decide +kernel
theorem src8624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8624 := sourceExtend h (src8616 h) ok8616
private def t8624 : Array Src := #[.base (.forbidden [(1,192),(3,260),(0,528)]),.base (.forbidden [(1,192),(3,260),(2,528)]),.base (.forbidden [(2,192),(0,260),(1,528)]),.base (.forbidden [(2,192),(0,260),(3,528)]),.base (.forbidden [(2,192),(1,260),(0,528)]),.base (.forbidden [(2,192),(1,260),(3,528)]),.base (.forbidden [(2,192),(3,260),(0,528)]),.base (.forbidden [(2,192),(3,260),(1,528)])]
private theorem ok8624 : sourceBatch canon pool i pins db 8624 t8624=true := by decide +kernel
theorem src8632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8632 := sourceExtend h (src8624 h) ok8624
private def t8632 : Array Src := #[.base (.forbidden [(3,192),(0,260),(1,528)]),.base (.forbidden [(3,192),(0,260),(2,528)]),.base (.forbidden [(3,192),(1,260),(0,528)]),.base (.forbidden [(3,192),(1,260),(2,528)]),.base (.forbidden [(3,192),(2,260),(0,528)]),.base (.forbidden [(3,192),(2,260),(1,528)]),.base (.forbidden [(1,192),(0,264),(2,513)]),.base (.forbidden [(1,192),(3,264),(0,513)])]
private theorem ok8632 : sourceBatch canon pool i pins db 8632 t8632=true := by decide +kernel
theorem src8640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8640 := sourceExtend h (src8632 h) ok8632
end FiveSorted
