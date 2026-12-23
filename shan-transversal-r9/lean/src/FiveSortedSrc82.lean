import FiveSortedSrc81

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5248 : Array Src := #[.base (.forbidden [(3,67),(2,260),(0,520)]),.base (.forbidden [(3,67),(2,260),(1,520)]),.base (.forbidden [(0,67),(1,260),(2,528)]),.base (.forbidden [(0,67),(3,260),(2,528)]),.base (.forbidden [(1,67),(0,260),(2,528)]),.base (.forbidden [(1,67),(0,260),(3,528)]),.base (.forbidden [(1,67),(2,260),(0,528)]),.base (.forbidden [(1,67),(2,260),(3,528)])]
private theorem ok5248 : sourceBatch canon pool i pins db 5248 t5248=true := by decide +kernel
theorem src5256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5256 := sourceExtend h (src5248 h) ok5248
private def t5256 : Array Src := #[.base (.forbidden [(1,67),(3,260),(2,528)]),.base (.forbidden [(2,67),(0,260),(1,528)]),.base (.forbidden [(2,67),(0,260),(3,528)]),.base (.forbidden [(2,67),(3,260),(0,528)]),.base (.forbidden [(2,67),(3,260),(1,528)]),.base (.forbidden [(3,67),(0,260),(2,528)]),.base (.forbidden [(3,67),(1,260),(2,528)]),.base (.forbidden [(3,67),(2,260),(0,528)])]
private theorem ok5256 : sourceBatch canon pool i pins db 5256 t5256=true := by decide +kernel
theorem src5264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5264 := sourceExtend h (src5256 h) ok5256
private def t5264 : Array Src := #[.base (.forbidden [(0,67),(3,260),(1,544)]),.base (.forbidden [(1,67),(0,260),(3,544)]),.base (.forbidden [(1,67),(2,260),(0,544)]),.base (.forbidden [(1,67),(2,260),(3,544)]),.base (.forbidden [(1,67),(3,260),(0,544)]),.base (.forbidden [(1,67),(3,260),(2,544)]),.base (.forbidden [(2,67),(0,260),(1,544)]),.base (.forbidden [(2,67),(0,260),(3,544)])]
private theorem ok5264 : sourceBatch canon pool i pins db 5264 t5264=true := by decide +kernel
theorem src5272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5272 := sourceExtend h (src5264 h) ok5264
private def t5272 : Array Src := #[.base (.forbidden [(2,67),(1,260),(0,544)]),.base (.forbidden [(2,67),(1,260),(3,544)]),.base (.forbidden [(2,67),(3,260),(1,544)]),.base (.forbidden [(3,67),(0,260),(2,544)]),.base (.forbidden [(3,67),(1,260),(2,544)]),.base (.forbidden [(3,67),(2,260),(0,544)]),.base (.forbidden [(3,67),(2,260),(1,544)]),.base (.forbidden [(0,67),(1,260),(3,640)])]
private theorem ok5272 : sourceBatch canon pool i pins db 5272 t5272=true := by decide +kernel
theorem src5280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5280 := sourceExtend h (src5272 h) ok5272
private def t5280 : Array Src := #[.base (.forbidden [(0,67),(2,260),(3,640)]),.base (.forbidden [(1,67),(0,260),(3,640)]),.base (.forbidden [(1,67),(2,260),(3,640)]),.base (.forbidden [(2,67),(0,260),(3,640)]),.base (.forbidden [(2,67),(1,260),(3,640)]),.base (.forbidden [(1,67),(0,264),(2,516)]),.base (.forbidden [(1,67),(2,264),(3,516)]),.base (.forbidden [(1,67),(3,264),(0,516)])]
private theorem ok5280 : sourceBatch canon pool i pins db 5280 t5280=true := by decide +kernel
theorem src5288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5288 := sourceExtend h (src5280 h) ok5280
private def t5288 : Array Src := #[.base (.forbidden [(1,67),(3,264),(2,516)]),.base (.forbidden [(2,67),(0,264),(1,516)]),.base (.forbidden [(2,67),(1,264),(0,516)]),.base (.forbidden [(2,67),(1,264),(3,516)]),.base (.forbidden [(2,67),(3,264),(1,516)]),.base (.forbidden [(3,67),(0,264),(1,516)]),.base (.forbidden [(3,67),(0,264),(2,516)]),.base (.forbidden [(3,67),(1,264),(2,516)])]
private theorem ok5288 : sourceBatch canon pool i pins db 5288 t5288=true := by decide +kernel
theorem src5296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5296 := sourceExtend h (src5288 h) ok5288
private def t5296 : Array Src := #[.base (.forbidden [(3,67),(2,264),(0,516)]),.base (.forbidden [(3,67),(2,264),(1,516)]),.base (.forbidden [(0,67),(1,264),(3,528)]),.base (.forbidden [(0,67),(3,264),(2,528)]),.base (.forbidden [(1,67),(0,264),(2,528)]),.base (.forbidden [(1,67),(0,264),(3,528)]),.base (.forbidden [(1,67),(2,264),(0,528)]),.base (.forbidden [(1,67),(2,264),(3,528)])]
private theorem ok5296 : sourceBatch canon pool i pins db 5296 t5296=true := by decide +kernel
theorem src5304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5304 := sourceExtend h (src5296 h) ok5296
private def t5304 : Array Src := #[.base (.forbidden [(1,67),(3,264),(0,528)]),.base (.forbidden [(1,67),(3,264),(2,528)]),.base (.forbidden [(2,67),(0,264),(1,528)]),.base (.forbidden [(2,67),(0,264),(3,528)]),.base (.forbidden [(2,67),(1,264),(3,528)]),.base (.forbidden [(2,67),(3,264),(0,528)]),.base (.forbidden [(2,67),(3,264),(1,528)]),.base (.forbidden [(3,67),(0,264),(1,528)])]
private theorem ok5304 : sourceBatch canon pool i pins db 5304 t5304=true := by decide +kernel
theorem src5312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5312 := sourceExtend h (src5304 h) ok5304
end FiveSorted
