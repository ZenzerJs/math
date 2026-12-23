import FiveSortedSrc83

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5376 : Array Src := #[.base (.forbidden [(2,67),(0,272),(3,544)]),.base (.forbidden [(2,67),(1,272),(0,544)]),.base (.forbidden [(2,67),(1,272),(3,544)]),.base (.forbidden [(2,67),(3,272),(0,544)]),.base (.forbidden [(2,67),(3,272),(1,544)]),.base (.forbidden [(3,67),(0,272),(2,544)]),.base (.forbidden [(3,67),(1,272),(0,544)]),.base (.forbidden [(3,67),(1,272),(2,544)])]
private theorem ok5376 : sourceBatch canon pool i pins db 5376 t5376=true := by decide +kernel
theorem src5384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5384 := sourceExtend h (src5376 h) ok5376
private def t5384 : Array Src := #[.base (.forbidden [(3,67),(2,272),(0,544)]),.base (.forbidden [(3,67),(2,272),(1,544)]),.base (.forbidden [(0,67),(1,272),(3,640)]),.base (.forbidden [(0,67),(2,272),(3,640)]),.base (.forbidden [(1,67),(0,272),(3,640)]),.base (.forbidden [(1,67),(2,272),(3,640)]),.base (.forbidden [(2,67),(0,272),(3,640)]),.base (.forbidden [(2,67),(1,272),(3,640)])]
private theorem ok5384 : sourceBatch canon pool i pins db 5384 t5384=true := by decide +kernel
theorem src5392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5392 := sourceExtend h (src5384 h) ok5384
private def t5392 : Array Src := #[.base (.forbidden [(0,67),(1,288),(2,516)]),.base (.forbidden [(0,67),(3,288),(1,516)]),.base (.forbidden [(1,67),(0,288),(2,516)]),.base (.forbidden [(1,67),(0,288),(3,516)]),.base (.forbidden [(1,67),(2,288),(3,516)]),.base (.forbidden [(1,67),(3,288),(0,516)]),.base (.forbidden [(1,67),(3,288),(2,516)]),.base (.forbidden [(2,67),(0,288),(1,516)])]
private theorem ok5392 : sourceBatch canon pool i pins db 5392 t5392=true := by decide +kernel
theorem src5400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5400 := sourceExtend h (src5392 h) ok5392
private def t5400 : Array Src := #[.base (.forbidden [(2,67),(0,288),(3,516)]),.base (.forbidden [(2,67),(1,288),(0,516)]),.base (.forbidden [(2,67),(1,288),(3,516)]),.base (.forbidden [(2,67),(3,288),(1,516)]),.base (.forbidden [(3,67),(0,288),(1,516)]),.base (.forbidden [(3,67),(0,288),(2,516)]),.base (.forbidden [(3,67),(1,288),(2,516)]),.base (.forbidden [(3,67),(2,288),(0,516)])]
private theorem ok5400 : sourceBatch canon pool i pins db 5400 t5400=true := by decide +kernel
theorem src5408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5408 := sourceExtend h (src5400 h) ok5400
private def t5408 : Array Src := #[.base (.forbidden [(3,67),(2,288),(1,516)]),.base (.forbidden [(1,67),(0,288),(2,520)]),.base (.forbidden [(1,67),(0,288),(3,520)]),.base (.forbidden [(1,67),(2,288),(0,520)]),.base (.forbidden [(1,67),(2,288),(3,520)]),.base (.forbidden [(1,67),(3,288),(2,520)]),.base (.forbidden [(2,67),(0,288),(1,520)]),.base (.forbidden [(2,67),(0,288),(3,520)])]
private theorem ok5408 : sourceBatch canon pool i pins db 5408 t5408=true := by decide +kernel
theorem src5416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5416 := sourceExtend h (src5408 h) ok5408
private def t5416 : Array Src := #[.base (.forbidden [(2,67),(1,288),(0,520)]),.base (.forbidden [(2,67),(1,288),(3,520)]),.base (.forbidden [(2,67),(3,288),(0,520)]),.base (.forbidden [(2,67),(3,288),(1,520)]),.base (.forbidden [(3,67),(0,288),(2,520)]),.base (.forbidden [(3,67),(1,288),(2,520)]),.base (.forbidden [(3,67),(2,288),(0,520)]),.base (.forbidden [(1,67),(0,288),(2,528)])]
private theorem ok5416 : sourceBatch canon pool i pins db 5416 t5416=true := by decide +kernel
theorem src5424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5424 := sourceExtend h (src5416 h) ok5416
private def t5424 : Array Src := #[.base (.forbidden [(1,67),(0,288),(3,528)]),.base (.forbidden [(1,67),(2,288),(3,528)]),.base (.forbidden [(1,67),(3,288),(2,528)]),.base (.forbidden [(2,67),(0,288),(1,528)]),.base (.forbidden [(2,67),(0,288),(3,528)]),.base (.forbidden [(2,67),(1,288),(0,528)]),.base (.forbidden [(2,67),(1,288),(3,528)]),.base (.forbidden [(2,67),(3,288),(0,528)])]
private theorem ok5424 : sourceBatch canon pool i pins db 5424 t5424=true := by decide +kernel
theorem src5432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5432 := sourceExtend h (src5424 h) ok5424
private def t5432 : Array Src := #[.base (.forbidden [(2,67),(3,288),(1,528)]),.base (.forbidden [(3,67),(0,288),(1,528)]),.base (.forbidden [(3,67),(0,288),(2,528)]),.base (.forbidden [(3,67),(1,288),(2,528)]),.base (.forbidden [(3,67),(2,288),(0,528)]),.base (.forbidden [(3,67),(2,288),(1,528)]),.base (.forbidden [(0,67),(1,288),(3,640)]),.base (.forbidden [(0,67),(2,288),(3,640)])]
private theorem ok5432 : sourceBatch canon pool i pins db 5432 t5432=true := by decide +kernel
theorem src5440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5440 := sourceExtend h (src5432 h) ok5432
end FiveSorted
