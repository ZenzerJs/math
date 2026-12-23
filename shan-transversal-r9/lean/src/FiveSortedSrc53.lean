import FiveSortedSrc52

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3392 : Array Src := #[.base (.forbidden [(1,42),(0,80),(2,384)]),.base (.forbidden [(1,42),(0,80),(3,384)]),.base (.forbidden [(1,42),(2,80),(3,384)]),.base (.forbidden [(1,42),(3,80),(2,384)]),.base (.forbidden [(2,42),(0,80),(3,384)]),.base (.forbidden [(2,42),(1,80),(3,384)]),.base (.forbidden [(3,42),(0,80),(2,384)]),.base (.forbidden [(3,42),(1,80),(2,384)])]
private theorem ok3392 : sourceBatch canon pool i pins db 3392 t3392=true := by decide +kernel
theorem src3400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3400 := sourceExtend h (src3392 h) ok3392
private def t3400 : Array Src := #[.base (.forbidden [(1,42),(3,80),(2,513)]),.base (.forbidden [(2,42),(0,80),(1,513)]),.base (.forbidden [(2,42),(3,80),(0,513)]),.base (.forbidden [(3,42),(0,80),(1,513)]),.base (.forbidden [(3,42),(2,80),(1,513)]),.base (.forbidden [(0,42),(1,80),(2,516)]),.base (.forbidden [(1,42),(0,80),(3,516)]),.base (.forbidden [(2,42),(3,80),(0,516)])]
private theorem ok3400 : sourceBatch canon pool i pins db 3400 t3400=true := by decide +kernel
theorem src3408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3408 := sourceExtend h (src3400 h) ok3400
private def t3408 : Array Src := #[.base (.forbidden [(3,42),(0,80),(2,516)]),.base (.forbidden [(3,42),(1,80),(2,516)]),.base (.forbidden [(0,42),(1,80),(3,640)]),.base (.forbidden [(0,42),(2,80),(3,640)]),.base (.forbidden [(1,42),(0,80),(3,640)]),.base (.forbidden [(1,42),(2,80),(3,640)]),.base (.forbidden [(2,42),(0,80),(3,640)]),.base (.forbidden [(2,42),(1,80),(3,640)])]
private theorem ok3408 : sourceBatch canon pool i pins db 3408 t3408=true := by decide +kernel
theorem src3416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3416 := sourceExtend h (src3408 h) ok3408
private def t3416 : Array Src := #[.base (.forbidden [(0,42),(3,80),(2,768)]),.base (.forbidden [(1,42),(2,80),(0,768)]),.base (.forbidden [(1,42),(3,80),(0,768)]),.base (.forbidden [(2,42),(0,80),(1,768)]),.base (.forbidden [(2,42),(1,80),(0,768)]),.base (.forbidden [(2,42),(3,80),(0,768)]),.base (.forbidden [(2,42),(3,80),(1,768)]),.base (.forbidden [(3,42),(0,80),(2,768)])]
private theorem ok3416 : sourceBatch canon pool i pins db 3416 t3416=true := by decide +kernel
theorem src3424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3424 := sourceExtend h (src3416 h) ok3416
private def t3424 : Array Src := #[.base (.forbidden [(3,42),(1,80),(0,768)]),.base (.forbidden [(3,42),(1,80),(2,768)]),.base (.forbidden [(3,42),(2,80),(0,768)]),.base (.forbidden [(3,42),(2,80),(1,768)]),.base (.forbidden [(1,42),(0,129),(3,260)]),.base (.forbidden [(2,42),(0,129),(1,260)]),.base (.forbidden [(2,42),(0,129),(3,260)]),.base (.forbidden [(3,42),(0,129),(1,260)])]
private theorem ok3424 : sourceBatch canon pool i pins db 3424 t3424=true := by decide +kernel
theorem src3432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3432 := sourceExtend h (src3424 h) ok3424
private def t3432 : Array Src := #[.base (.forbidden [(3,42),(0,129),(2,260)]),.base (.forbidden [(1,42),(0,129),(2,272)]),.base (.forbidden [(1,42),(0,129),(3,272)]),.base (.forbidden [(2,42),(0,129),(1,272)]),.base (.forbidden [(2,42),(0,129),(3,272)]),.base (.forbidden [(3,42),(0,129),(1,272)]),.base (.forbidden [(3,42),(0,129),(2,272)]),.base (.forbidden [(1,42),(0,129),(2,320)])]
private theorem ok3432 : sourceBatch canon pool i pins db 3432 t3432=true := by decide +kernel
theorem src3440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3440 := sourceExtend h (src3432 h) ok3432
private def t3440 : Array Src := #[.base (.forbidden [(1,42),(0,129),(3,320)]),.base (.forbidden [(2,42),(0,129),(1,320)]),.base (.forbidden [(2,42),(0,129),(3,320)]),.base (.forbidden [(3,42),(0,129),(1,320)]),.base (.forbidden [(3,42),(0,129),(2,320)]),.base (.forbidden [(1,42),(0,129),(2,516)]),.base (.forbidden [(1,42),(0,129),(3,516)]),.base (.forbidden [(2,42),(0,129),(1,516)])]
private theorem ok3440 : sourceBatch canon pool i pins db 3440 t3440=true := by decide +kernel
theorem src3448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3448 := sourceExtend h (src3440 h) ok3440
private def t3448 : Array Src := #[.base (.forbidden [(2,42),(0,129),(3,516)]),.base (.forbidden [(3,42),(0,129),(1,516)]),.base (.forbidden [(3,42),(0,129),(2,516)]),.base (.forbidden [(1,42),(0,129),(2,528)]),.base (.forbidden [(1,42),(0,129),(3,528)]),.base (.forbidden [(2,42),(0,129),(1,528)]),.base (.forbidden [(2,42),(0,129),(3,528)]),.base (.forbidden [(3,42),(0,129),(1,528)])]
private theorem ok3448 : sourceBatch canon pool i pins db 3448 t3448=true := by decide +kernel
theorem src3456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3456 := sourceExtend h (src3448 h) ok3448
end FiveSorted
