import FiveSortedSrc117

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7552 : Array Src := #[.base (.forbidden [(0,136),(2,272),(3,544)]),.base (.forbidden [(0,136),(3,272),(1,544)]),.base (.forbidden [(0,136),(3,272),(2,544)]),.base (.forbidden [(1,136),(0,272),(2,544)]),.base (.forbidden [(1,136),(0,272),(3,544)]),.base (.forbidden [(1,136),(2,272),(0,544)]),.base (.forbidden [(1,136),(2,272),(3,544)]),.base (.forbidden [(1,136),(3,272),(0,544)])]
private theorem ok7552 : sourceBatch canon pool i pins db 7552 t7552=true := by decide +kernel
theorem src7560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7560 := sourceExtend h (src7552 h) ok7552
private def t7560 : Array Src := #[.base (.forbidden [(1,136),(3,272),(2,544)]),.base (.forbidden [(2,136),(0,272),(1,544)]),.base (.forbidden [(2,136),(0,272),(3,544)]),.base (.forbidden [(2,136),(1,272),(0,544)]),.base (.forbidden [(2,136),(1,272),(3,544)]),.base (.forbidden [(2,136),(3,272),(0,544)]),.base (.forbidden [(2,136),(3,272),(1,544)]),.base (.forbidden [(0,136),(1,288),(2,513)])]
private theorem ok7560 : sourceBatch canon pool i pins db 7560 t7560=true := by decide +kernel
theorem src7568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7568 := sourceExtend h (src7560 h) ok7560
private def t7568 : Array Src := #[.base (.forbidden [(0,136),(1,288),(3,513)]),.base (.forbidden [(0,136),(2,288),(1,513)]),.base (.forbidden [(0,136),(2,288),(3,513)]),.base (.forbidden [(0,136),(3,288),(1,513)]),.base (.forbidden [(0,136),(3,288),(2,513)]),.base (.forbidden [(1,136),(0,288),(2,513)]),.base (.forbidden [(1,136),(0,288),(3,513)]),.base (.forbidden [(1,136),(2,288),(0,513)])]
private theorem ok7568 : sourceBatch canon pool i pins db 7568 t7568=true := by decide +kernel
theorem src7576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7576 := sourceExtend h (src7568 h) ok7568
private def t7576 : Array Src := #[.base (.forbidden [(1,136),(2,288),(3,513)]),.base (.forbidden [(1,136),(3,288),(0,513)]),.base (.forbidden [(1,136),(3,288),(2,513)]),.base (.forbidden [(2,136),(0,288),(1,513)]),.base (.forbidden [(2,136),(0,288),(3,513)]),.base (.forbidden [(2,136),(1,288),(0,513)]),.base (.forbidden [(2,136),(1,288),(3,513)]),.base (.forbidden [(2,136),(3,288),(0,513)])]
private theorem ok7576 : sourceBatch canon pool i pins db 7576 t7576=true := by decide +kernel
theorem src7584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7584 := sourceExtend h (src7576 h) ok7576
private def t7584 : Array Src := #[.base (.forbidden [(2,136),(3,288),(1,513)]),.base (.forbidden [(3,136),(1,288),(2,513)]),.base (.forbidden [(3,136),(2,288),(1,513)]),.base (.forbidden [(0,136),(1,288),(2,516)]),.base (.forbidden [(0,136),(1,288),(3,516)]),.base (.forbidden [(0,136),(2,288),(1,516)]),.base (.forbidden [(0,136),(2,288),(3,516)]),.base (.forbidden [(0,136),(3,288),(1,516)])]
private theorem ok7584 : sourceBatch canon pool i pins db 7584 t7584=true := by decide +kernel
theorem src7592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7592 := sourceExtend h (src7584 h) ok7584
private def t7592 : Array Src := #[.base (.forbidden [(0,136),(3,288),(2,516)]),.base (.forbidden [(1,136),(0,288),(2,516)]),.base (.forbidden [(1,136),(0,288),(3,516)]),.base (.forbidden [(1,136),(2,288),(0,516)]),.base (.forbidden [(1,136),(2,288),(3,516)]),.base (.forbidden [(1,136),(3,288),(0,516)]),.base (.forbidden [(1,136),(3,288),(2,516)]),.base (.forbidden [(2,136),(0,288),(1,516)])]
private theorem ok7592 : sourceBatch canon pool i pins db 7592 t7592=true := by decide +kernel
theorem src7600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7600 := sourceExtend h (src7592 h) ok7592
private def t7600 : Array Src := #[.base (.forbidden [(2,136),(0,288),(3,516)]),.base (.forbidden [(2,136),(1,288),(0,516)]),.base (.forbidden [(2,136),(1,288),(3,516)]),.base (.forbidden [(2,136),(3,288),(0,516)]),.base (.forbidden [(2,136),(3,288),(1,516)]),.base (.forbidden [(3,136),(0,288),(1,516)]),.base (.forbidden [(3,136),(1,288),(0,516)]),.base (.forbidden [(3,136),(1,288),(2,516)])]
private theorem ok7600 : sourceBatch canon pool i pins db 7600 t7600=true := by decide +kernel
theorem src7608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7608 := sourceExtend h (src7600 h) ok7600
private def t7608 : Array Src := #[.base (.forbidden [(3,136),(2,288),(0,516)]),.base (.forbidden [(3,136),(2,288),(1,516)]),.base (.forbidden [(0,136),(1,288),(2,528)]),.base (.forbidden [(0,136),(1,288),(3,528)]),.base (.forbidden [(0,136),(2,288),(1,528)]),.base (.forbidden [(0,136),(2,288),(3,528)]),.base (.forbidden [(0,136),(3,288),(1,528)]),.base (.forbidden [(0,136),(3,288),(2,528)])]
private theorem ok7608 : sourceBatch canon pool i pins db 7608 t7608=true := by decide +kernel
theorem src7616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7616 := sourceExtend h (src7608 h) ok7608
end FiveSorted
