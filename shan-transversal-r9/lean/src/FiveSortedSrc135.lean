import FiveSortedSrc134

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8640 : Array Src := #[.base (.forbidden [(1,192),(3,264),(2,513)]),.base (.forbidden [(2,192),(0,264),(1,513)]),.base (.forbidden [(2,192),(0,264),(3,513)]),.base (.forbidden [(2,192),(1,264),(0,513)]),.base (.forbidden [(2,192),(1,264),(3,513)]),.base (.forbidden [(2,192),(3,264),(0,513)]),.base (.forbidden [(2,192),(3,264),(1,513)]),.base (.forbidden [(3,192),(0,264),(1,513)])]
private theorem ok8640 : sourceBatch canon pool i pins db 8640 t8640=true := by decide +kernel
theorem src8648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8648 := sourceExtend h (src8640 h) ok8640
private def t8648 : Array Src := #[.base (.forbidden [(3,192),(0,264),(2,513)]),.base (.forbidden [(3,192),(1,264),(0,513)]),.base (.forbidden [(3,192),(1,264),(2,513)]),.base (.forbidden [(3,192),(2,264),(0,513)]),.base (.forbidden [(3,192),(2,264),(1,513)]),.base (.forbidden [(1,192),(0,264),(2,514)]),.base (.forbidden [(1,192),(3,264),(0,514)]),.base (.forbidden [(1,192),(3,264),(2,514)])]
private theorem ok8648 : sourceBatch canon pool i pins db 8648 t8648=true := by decide +kernel
theorem src8656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8656 := sourceExtend h (src8648 h) ok8648
private def t8656 : Array Src := #[.base (.forbidden [(2,192),(0,264),(1,514)]),.base (.forbidden [(2,192),(0,264),(3,514)]),.base (.forbidden [(2,192),(1,264),(0,514)]),.base (.forbidden [(2,192),(1,264),(3,514)]),.base (.forbidden [(2,192),(3,264),(0,514)]),.base (.forbidden [(2,192),(3,264),(1,514)]),.base (.forbidden [(3,192),(0,264),(1,514)]),.base (.forbidden [(3,192),(0,264),(2,514)])]
private theorem ok8656 : sourceBatch canon pool i pins db 8656 t8656=true := by decide +kernel
theorem src8664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8664 := sourceExtend h (src8656 h) ok8656
private def t8664 : Array Src := #[.base (.forbidden [(3,192),(1,264),(0,514)]),.base (.forbidden [(3,192),(1,264),(2,514)]),.base (.forbidden [(3,192),(2,264),(0,514)]),.base (.forbidden [(3,192),(2,264),(1,514)]),.base (.forbidden [(1,192),(0,264),(2,516)]),.base (.forbidden [(1,192),(3,264),(0,516)]),.base (.forbidden [(1,192),(3,264),(2,516)]),.base (.forbidden [(2,192),(0,264),(1,516)])]
private theorem ok8664 : sourceBatch canon pool i pins db 8664 t8664=true := by decide +kernel
theorem src8672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8672 := sourceExtend h (src8664 h) ok8664
private def t8672 : Array Src := #[.base (.forbidden [(2,192),(0,264),(3,516)]),.base (.forbidden [(2,192),(1,264),(0,516)]),.base (.forbidden [(2,192),(1,264),(3,516)]),.base (.forbidden [(2,192),(3,264),(0,516)]),.base (.forbidden [(2,192),(3,264),(1,516)]),.base (.forbidden [(3,192),(0,264),(1,516)]),.base (.forbidden [(3,192),(0,264),(2,516)]),.base (.forbidden [(3,192),(1,264),(0,516)])]
private theorem ok8672 : sourceBatch canon pool i pins db 8672 t8672=true := by decide +kernel
theorem src8680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8680 := sourceExtend h (src8672 h) ok8672
private def t8680 : Array Src := #[.base (.forbidden [(3,192),(1,264),(2,516)]),.base (.forbidden [(3,192),(2,264),(0,516)]),.base (.forbidden [(3,192),(2,264),(1,516)]),.base (.forbidden [(1,192),(0,264),(2,544)]),.base (.forbidden [(1,192),(3,264),(0,544)]),.base (.forbidden [(1,192),(3,264),(2,544)]),.base (.forbidden [(2,192),(0,264),(1,544)]),.base (.forbidden [(2,192),(0,264),(3,544)])]
private theorem ok8680 : sourceBatch canon pool i pins db 8680 t8680=true := by decide +kernel
theorem src8688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8688 := sourceExtend h (src8680 h) ok8680
private def t8688 : Array Src := #[.base (.forbidden [(2,192),(1,264),(0,544)]),.base (.forbidden [(2,192),(1,264),(3,544)]),.base (.forbidden [(2,192),(3,264),(0,544)]),.base (.forbidden [(2,192),(3,264),(1,544)]),.base (.forbidden [(3,192),(0,264),(1,544)]),.base (.forbidden [(3,192),(0,264),(2,544)]),.base (.forbidden [(3,192),(1,264),(0,544)]),.base (.forbidden [(3,192),(1,264),(2,544)])]
private theorem ok8688 : sourceBatch canon pool i pins db 8688 t8688=true := by decide +kernel
theorem src8696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8696 := sourceExtend h (src8688 h) ok8688
private def t8696 : Array Src := #[.base (.forbidden [(3,192),(2,264),(0,544)]),.base (.forbidden [(3,192),(2,264),(1,544)]),.base (.forbidden [(1,192),(0,272),(2,513)]),.base (.forbidden [(1,192),(3,272),(0,513)]),.base (.forbidden [(1,192),(3,272),(2,513)]),.base (.forbidden [(2,192),(0,272),(1,513)]),.base (.forbidden [(2,192),(0,272),(3,513)]),.base (.forbidden [(2,192),(1,272),(0,513)])]
private theorem ok8696 : sourceBatch canon pool i pins db 8696 t8696=true := by decide +kernel
theorem src8704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8704 := sourceExtend h (src8696 h) ok8696
end FiveSorted
