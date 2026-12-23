import FiveSortedSrc82

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5312 : Array Src := #[.base (.forbidden [(3,67),(0,264),(2,528)]),.base (.forbidden [(3,67),(1,264),(0,528)]),.base (.forbidden [(3,67),(1,264),(2,528)]),.base (.forbidden [(3,67),(2,264),(0,528)]),.base (.forbidden [(3,67),(2,264),(1,528)]),.base (.forbidden [(0,67),(1,264),(2,544)]),.base (.forbidden [(1,67),(0,264),(3,544)]),.base (.forbidden [(1,67),(2,264),(3,544)])]
private theorem ok5312 : sourceBatch canon pool i pins db 5312 t5312=true := by decide +kernel
theorem src5320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5320 := sourceExtend h (src5312 h) ok5312
private def t5320 : Array Src := #[.base (.forbidden [(1,67),(3,264),(2,544)]),.base (.forbidden [(2,67),(0,264),(1,544)]),.base (.forbidden [(2,67),(0,264),(3,544)]),.base (.forbidden [(2,67),(1,264),(3,544)]),.base (.forbidden [(2,67),(3,264),(0,544)]),.base (.forbidden [(2,67),(3,264),(1,544)]),.base (.forbidden [(3,67),(0,264),(2,544)]),.base (.forbidden [(3,67),(1,264),(0,544)])]
private theorem ok5320 : sourceBatch canon pool i pins db 5320 t5320=true := by decide +kernel
theorem src5328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5328 := sourceExtend h (src5320 h) ok5320
private def t5328 : Array Src := #[.base (.forbidden [(3,67),(1,264),(2,544)]),.base (.forbidden [(3,67),(2,264),(0,544)]),.base (.forbidden [(3,67),(2,264),(1,544)]),.base (.forbidden [(0,67),(1,264),(3,640)]),.base (.forbidden [(0,67),(2,264),(3,640)]),.base (.forbidden [(1,67),(0,264),(3,640)]),.base (.forbidden [(1,67),(2,264),(3,640)]),.base (.forbidden [(2,67),(0,264),(3,640)])]
private theorem ok5328 : sourceBatch canon pool i pins db 5328 t5328=true := by decide +kernel
theorem src5336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5336 := sourceExtend h (src5328 h) ok5328
private def t5336 : Array Src := #[.base (.forbidden [(2,67),(1,264),(3,640)]),.base (.forbidden [(0,67),(2,272),(1,516)]),.base (.forbidden [(1,67),(0,272),(2,516)]),.base (.forbidden [(1,67),(0,272),(3,516)]),.base (.forbidden [(1,67),(3,272),(0,516)]),.base (.forbidden [(1,67),(3,272),(2,516)]),.base (.forbidden [(2,67),(0,272),(1,516)]),.base (.forbidden [(2,67),(0,272),(3,516)])]
private theorem ok5336 : sourceBatch canon pool i pins db 5336 t5336=true := by decide +kernel
theorem src5344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5344 := sourceExtend h (src5336 h) ok5336
private def t5344 : Array Src := #[.base (.forbidden [(2,67),(1,272),(0,516)]),.base (.forbidden [(2,67),(3,272),(0,516)]),.base (.forbidden [(2,67),(3,272),(1,516)]),.base (.forbidden [(3,67),(0,272),(1,516)]),.base (.forbidden [(3,67),(0,272),(2,516)]),.base (.forbidden [(3,67),(1,272),(0,516)]),.base (.forbidden [(3,67),(1,272),(2,516)]),.base (.forbidden [(3,67),(2,272),(0,516)])]
private theorem ok5344 : sourceBatch canon pool i pins db 5344 t5344=true := by decide +kernel
theorem src5352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5352 := sourceExtend h (src5344 h) ok5344
private def t5352 : Array Src := #[.base (.forbidden [(0,67),(1,272),(3,520)]),.base (.forbidden [(0,67),(3,272),(2,520)]),.base (.forbidden [(1,67),(0,272),(2,520)]),.base (.forbidden [(1,67),(0,272),(3,520)]),.base (.forbidden [(1,67),(2,272),(3,520)]),.base (.forbidden [(1,67),(3,272),(0,520)]),.base (.forbidden [(1,67),(3,272),(2,520)]),.base (.forbidden [(2,67),(0,272),(1,520)])]
private theorem ok5352 : sourceBatch canon pool i pins db 5352 t5352=true := by decide +kernel
theorem src5360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5360 := sourceExtend h (src5352 h) ok5352
private def t5360 : Array Src := #[.base (.forbidden [(2,67),(0,272),(3,520)]),.base (.forbidden [(2,67),(1,272),(0,520)]),.base (.forbidden [(2,67),(1,272),(3,520)]),.base (.forbidden [(2,67),(3,272),(0,520)]),.base (.forbidden [(2,67),(3,272),(1,520)]),.base (.forbidden [(3,67),(0,272),(2,520)]),.base (.forbidden [(3,67),(1,272),(0,520)]),.base (.forbidden [(3,67),(1,272),(2,520)])]
private theorem ok5360 : sourceBatch canon pool i pins db 5360 t5360=true := by decide +kernel
theorem src5368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5368 := sourceExtend h (src5360 h) ok5360
private def t5368 : Array Src := #[.base (.forbidden [(3,67),(2,272),(0,520)]),.base (.forbidden [(3,67),(2,272),(1,520)]),.base (.forbidden [(1,67),(0,272),(2,544)]),.base (.forbidden [(1,67),(2,272),(0,544)]),.base (.forbidden [(1,67),(2,272),(3,544)]),.base (.forbidden [(1,67),(3,272),(0,544)]),.base (.forbidden [(1,67),(3,272),(2,544)]),.base (.forbidden [(2,67),(0,272),(1,544)])]
private theorem ok5368 : sourceBatch canon pool i pins db 5368 t5368=true := by decide +kernel
theorem src5376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5376 := sourceExtend h (src5368 h) ok5368
end FiveSorted
