import FiveSortedSrc55

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3584 : Array Src := #[.base (.forbidden [(3,42),(2,144),(1,257)]),.base (.forbidden [(0,42),(1,144),(2,260)]),.base (.forbidden [(0,42),(1,144),(3,260)]),.base (.forbidden [(0,42),(2,144),(1,260)]),.base (.forbidden [(0,42),(2,144),(3,260)]),.base (.forbidden [(1,42),(2,144),(0,260)]),.base (.forbidden [(1,42),(2,144),(3,260)]),.base (.forbidden [(2,42),(0,144),(1,260)])]
private theorem ok3584 : sourceBatch canon pool i pins db 3584 t3584=true := by decide +kernel
theorem src3592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3592 := sourceExtend h (src3584 h) ok3584
private def t3592 : Array Src := #[.base (.forbidden [(2,42),(1,144),(0,260)]),.base (.forbidden [(2,42),(1,144),(3,260)]),.base (.forbidden [(3,42),(0,144),(1,260)]),.base (.forbidden [(3,42),(1,144),(0,260)]),.base (.forbidden [(3,42),(1,144),(2,260)]),.base (.forbidden [(3,42),(2,144),(0,260)]),.base (.forbidden [(3,42),(2,144),(1,260)]),.base (.forbidden [(0,42),(1,144),(2,320)])]
private theorem ok3592 : sourceBatch canon pool i pins db 3592 t3592=true := by decide +kernel
theorem src3600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3600 := sourceExtend h (src3592 h) ok3592
private def t3600 : Array Src := #[.base (.forbidden [(0,42),(1,144),(3,320)]),.base (.forbidden [(0,42),(2,144),(1,320)]),.base (.forbidden [(0,42),(2,144),(3,320)]),.base (.forbidden [(1,42),(0,144),(3,320)]),.base (.forbidden [(1,42),(2,144),(0,320)]),.base (.forbidden [(1,42),(2,144),(3,320)]),.base (.forbidden [(2,42),(0,144),(1,320)]),.base (.forbidden [(2,42),(0,144),(3,320)])]
private theorem ok3600 : sourceBatch canon pool i pins db 3600 t3600=true := by decide +kernel
theorem src3608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3608 := sourceExtend h (src3600 h) ok3600
private def t3608 : Array Src := #[.base (.forbidden [(2,42),(1,144),(0,320)]),.base (.forbidden [(2,42),(1,144),(3,320)]),.base (.forbidden [(3,42),(0,144),(1,320)]),.base (.forbidden [(3,42),(1,144),(0,320)]),.base (.forbidden [(3,42),(1,144),(2,320)]),.base (.forbidden [(3,42),(2,144),(0,320)]),.base (.forbidden [(3,42),(2,144),(1,320)]),.base (.forbidden [(0,42),(1,144),(2,513)])]
private theorem ok3608 : sourceBatch canon pool i pins db 3608 t3608=true := by decide +kernel
theorem src3616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3616 := sourceExtend h (src3608 h) ok3608
private def t3616 : Array Src := #[.base (.forbidden [(0,42),(1,144),(3,513)]),.base (.forbidden [(0,42),(2,144),(1,513)]),.base (.forbidden [(0,42),(2,144),(3,513)]),.base (.forbidden [(1,42),(2,144),(3,513)]),.base (.forbidden [(2,42),(0,144),(1,513)]),.base (.forbidden [(2,42),(1,144),(0,513)]),.base (.forbidden [(2,42),(1,144),(3,513)]),.base (.forbidden [(3,42),(0,144),(1,513)])]
private theorem ok3616 : sourceBatch canon pool i pins db 3616 t3616=true := by decide +kernel
theorem src3624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3624 := sourceExtend h (src3616 h) ok3616
private def t3624 : Array Src := #[.base (.forbidden [(3,42),(1,144),(0,513)]),.base (.forbidden [(3,42),(1,144),(2,513)]),.base (.forbidden [(3,42),(2,144),(0,513)]),.base (.forbidden [(3,42),(2,144),(1,513)]),.base (.forbidden [(0,42),(1,144),(2,516)]),.base (.forbidden [(0,42),(1,144),(3,516)]),.base (.forbidden [(0,42),(2,144),(1,516)]),.base (.forbidden [(0,42),(2,144),(3,516)])]
private theorem ok3624 : sourceBatch canon pool i pins db 3624 t3624=true := by decide +kernel
theorem src3632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3632 := sourceExtend h (src3624 h) ok3624
private def t3632 : Array Src := #[.base (.forbidden [(0,42),(3,144),(2,516)]),.base (.forbidden [(1,42),(2,144),(0,516)]),.base (.forbidden [(2,42),(0,144),(1,516)]),.base (.forbidden [(2,42),(1,144),(0,516)]),.base (.forbidden [(2,42),(1,144),(3,516)]),.base (.forbidden [(3,42),(1,144),(0,516)]),.base (.forbidden [(3,42),(1,144),(2,516)]),.base (.forbidden [(3,42),(2,144),(0,516)])]
private theorem ok3632 : sourceBatch canon pool i pins db 3632 t3632=true := by decide +kernel
theorem src3640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3640 := sourceExtend h (src3632 h) ok3632
private def t3640 : Array Src := #[.base (.forbidden [(3,42),(2,144),(1,516)]),.base (.forbidden [(0,42),(1,144),(2,576)]),.base (.forbidden [(0,42),(1,144),(3,576)]),.base (.forbidden [(0,42),(2,144),(1,576)]),.base (.forbidden [(0,42),(2,144),(3,576)]),.base (.forbidden [(1,42),(0,144),(2,576)]),.base (.forbidden [(1,42),(2,144),(0,576)]),.base (.forbidden [(1,42),(2,144),(3,576)])]
private theorem ok3640 : sourceBatch canon pool i pins db 3640 t3640=true := by decide +kernel
theorem src3648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3648 := sourceExtend h (src3640 h) ok3640
end FiveSorted
