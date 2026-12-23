import FiveSortedSrc84

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5440 : Array Src := #[.base (.forbidden [(1,67),(0,288),(3,640)]),.base (.forbidden [(1,67),(2,288),(3,640)]),.base (.forbidden [(2,67),(0,288),(3,640)]),.base (.forbidden [(2,67),(1,288),(3,640)]),.base (.forbidden [(0,67),(2,384),(1,516)]),.base (.forbidden [(0,67),(3,384),(1,516)]),.base (.forbidden [(0,67),(3,384),(2,516)]),.base (.forbidden [(1,67),(2,384),(0,516)])]
private theorem ok5440 : sourceBatch canon pool i pins db 5440 t5440=true := by decide +kernel
theorem src5448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5448 := sourceExtend h (src5440 h) ok5440
private def t5448 : Array Src := #[.base (.forbidden [(1,67),(3,384),(0,516)]),.base (.forbidden [(1,67),(3,384),(2,516)]),.base (.forbidden [(2,67),(3,384),(0,516)]),.base (.forbidden [(2,67),(3,384),(1,516)]),.base (.forbidden [(3,67),(2,384),(0,516)]),.base (.forbidden [(3,67),(2,384),(1,516)]),.base (.forbidden [(0,67),(2,384),(1,520)]),.base (.forbidden [(0,67),(3,384),(1,520)])]
private theorem ok5448 : sourceBatch canon pool i pins db 5448 t5448=true := by decide +kernel
theorem src5456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5456 := sourceExtend h (src5448 h) ok5448
private def t5456 : Array Src := #[.base (.forbidden [(0,67),(3,384),(2,520)]),.base (.forbidden [(1,67),(2,384),(0,520)]),.base (.forbidden [(1,67),(2,384),(3,520)]),.base (.forbidden [(1,67),(3,384),(0,520)]),.base (.forbidden [(1,67),(3,384),(2,520)]),.base (.forbidden [(2,67),(3,384),(0,520)]),.base (.forbidden [(2,67),(3,384),(1,520)]),.base (.forbidden [(3,67),(2,384),(0,520)])]
private theorem ok5456 : sourceBatch canon pool i pins db 5456 t5456=true := by decide +kernel
theorem src5464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5464 := sourceExtend h (src5456 h) ok5456
private def t5464 : Array Src := #[.base (.forbidden [(3,67),(2,384),(1,520)]),.base (.forbidden [(0,67),(1,384),(2,528)]),.base (.forbidden [(0,67),(2,384),(1,528)]),.base (.forbidden [(0,67),(3,384),(1,528)]),.base (.forbidden [(0,67),(3,384),(2,528)]),.base (.forbidden [(1,67),(0,384),(2,528)]),.base (.forbidden [(1,67),(2,384),(0,528)]),.base (.forbidden [(1,67),(2,384),(3,528)])]
private theorem ok5464 : sourceBatch canon pool i pins db 5464 t5464=true := by decide +kernel
theorem src5472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5472 := sourceExtend h (src5464 h) ok5464
private def t5472 : Array Src := #[.base (.forbidden [(1,67),(3,384),(0,528)]),.base (.forbidden [(1,67),(3,384),(2,528)]),.base (.forbidden [(2,67),(3,384),(0,528)]),.base (.forbidden [(2,67),(3,384),(1,528)]),.base (.forbidden [(3,67),(2,384),(0,528)]),.base (.forbidden [(3,67),(2,384),(1,528)]),.base (.forbidden [(0,67),(2,384),(1,544)]),.base (.forbidden [(0,67),(3,384),(1,544)])]
private theorem ok5472 : sourceBatch canon pool i pins db 5472 t5472=true := by decide +kernel
theorem src5480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5480 := sourceExtend h (src5472 h) ok5472
private def t5480 : Array Src := #[.base (.forbidden [(0,67),(3,384),(2,544)]),.base (.forbidden [(1,67),(2,384),(0,544)]),.base (.forbidden [(1,67),(3,384),(0,544)]),.base (.forbidden [(1,67),(3,384),(2,544)]),.base (.forbidden [(2,67),(3,384),(0,544)]),.base (.forbidden [(2,67),(3,384),(1,544)]),.base (.forbidden [(3,67),(2,384),(0,544)]),.base (.forbidden [(3,67),(2,384),(1,544)])]
private theorem ok5480 : sourceBatch canon pool i pins db 5480 t5480=true := by decide +kernel
theorem src5488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5488 := sourceExtend h (src5480 h) ok5480
private def t5488 : Array Src := #[.base (.forbidden [(1,68),(0,129),(2,272)]),.base (.forbidden [(1,68),(0,129),(3,272)]),.base (.forbidden [(2,68),(0,129),(1,272)]),.base (.forbidden [(2,68),(0,129),(3,272)]),.base (.forbidden [(3,68),(0,129),(1,272)]),.base (.forbidden [(3,68),(0,129),(2,272)]),.base (.forbidden [(1,68),(0,129),(2,528)]),.base (.forbidden [(1,68),(0,129),(3,528)])]
private theorem ok5488 : sourceBatch canon pool i pins db 5488 t5488=true := by decide +kernel
theorem src5496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5496 := sourceExtend h (src5488 h) ok5488
private def t5496 : Array Src := #[.base (.forbidden [(2,68),(0,129),(1,528)]),.base (.forbidden [(2,68),(0,129),(3,528)]),.base (.forbidden [(3,68),(0,129),(1,528)]),.base (.forbidden [(3,68),(0,129),(2,528)]),.base (.forbidden [(1,68),(0,129),(2,768)]),.base (.forbidden [(1,68),(0,129),(3,768)]),.base (.forbidden [(2,68),(0,129),(1,768)]),.base (.forbidden [(2,68),(0,129),(3,768)])]
private theorem ok5496 : sourceBatch canon pool i pins db 5496 t5496=true := by decide +kernel
theorem src5504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5504 := sourceExtend h (src5496 h) ok5496
end FiveSorted
