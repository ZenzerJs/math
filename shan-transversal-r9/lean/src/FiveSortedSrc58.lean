import FiveSortedSrc57

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3712 : Array Src := #[.base (.forbidden [(2,42),(3,192),(0,272)]),.base (.forbidden [(2,42),(3,192),(1,272)]),.base (.forbidden [(3,42),(1,192),(0,272)]),.base (.forbidden [(3,42),(2,192),(0,272)]),.base (.forbidden [(3,42),(2,192),(1,272)]),.base (.forbidden [(0,42),(1,192),(2,513)]),.base (.forbidden [(0,42),(2,192),(1,513)]),.base (.forbidden [(0,42),(2,192),(3,513)])]
private theorem ok3712 : sourceBatch canon pool i pins db 3712 t3712=true := by decide +kernel
theorem src3720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3720 := sourceExtend h (src3712 h) ok3712
private def t3720 : Array Src := #[.base (.forbidden [(0,42),(3,192),(1,513)]),.base (.forbidden [(0,42),(3,192),(2,513)]),.base (.forbidden [(1,42),(2,192),(0,513)]),.base (.forbidden [(1,42),(2,192),(3,513)]),.base (.forbidden [(1,42),(3,192),(0,513)]),.base (.forbidden [(1,42),(3,192),(2,513)]),.base (.forbidden [(2,42),(1,192),(0,513)]),.base (.forbidden [(2,42),(3,192),(0,513)])]
private theorem ok3720 : sourceBatch canon pool i pins db 3720 t3720=true := by decide +kernel
theorem src3728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3728 := sourceExtend h (src3720 h) ok3720
private def t3728 : Array Src := #[.base (.forbidden [(2,42),(3,192),(1,513)]),.base (.forbidden [(3,42),(1,192),(0,513)]),.base (.forbidden [(3,42),(1,192),(2,513)]),.base (.forbidden [(3,42),(2,192),(0,513)]),.base (.forbidden [(3,42),(2,192),(1,513)]),.base (.forbidden [(0,42),(1,192),(2,516)]),.base (.forbidden [(0,42),(2,192),(1,516)]),.base (.forbidden [(0,42),(2,192),(3,516)])]
private theorem ok3728 : sourceBatch canon pool i pins db 3728 t3728=true := by decide +kernel
theorem src3736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3736 := sourceExtend h (src3728 h) ok3728
private def t3736 : Array Src := #[.base (.forbidden [(0,42),(3,192),(1,516)]),.base (.forbidden [(0,42),(3,192),(2,516)]),.base (.forbidden [(1,42),(2,192),(0,516)]),.base (.forbidden [(1,42),(2,192),(3,516)]),.base (.forbidden [(1,42),(3,192),(0,516)]),.base (.forbidden [(1,42),(3,192),(2,516)]),.base (.forbidden [(2,42),(1,192),(0,516)]),.base (.forbidden [(3,42),(1,192),(2,516)])]
private theorem ok3736 : sourceBatch canon pool i pins db 3736 t3736=true := by decide +kernel
theorem src3744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3744 := sourceExtend h (src3736 h) ok3736
private def t3744 : Array Src := #[.base (.forbidden [(3,42),(2,192),(0,516)]),.base (.forbidden [(3,42),(2,192),(1,516)]),.base (.forbidden [(0,42),(1,192),(2,528)]),.base (.forbidden [(0,42),(2,192),(1,528)]),.base (.forbidden [(0,42),(2,192),(3,528)]),.base (.forbidden [(0,42),(3,192),(1,528)]),.base (.forbidden [(0,42),(3,192),(2,528)]),.base (.forbidden [(1,42),(2,192),(0,528)])]
private theorem ok3744 : sourceBatch canon pool i pins db 3744 t3744=true := by decide +kernel
theorem src3752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3752 := sourceExtend h (src3744 h) ok3744
private def t3752 : Array Src := #[.base (.forbidden [(1,42),(2,192),(3,528)]),.base (.forbidden [(1,42),(3,192),(0,528)]),.base (.forbidden [(2,42),(1,192),(0,528)]),.base (.forbidden [(2,42),(3,192),(0,528)]),.base (.forbidden [(2,42),(3,192),(1,528)]),.base (.forbidden [(3,42),(1,192),(0,528)]),.base (.forbidden [(3,42),(1,192),(2,528)]),.base (.forbidden [(3,42),(2,192),(0,528)])]
private theorem ok3752 : sourceBatch canon pool i pins db 3752 t3752=true := by decide +kernel
theorem src3760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3760 := sourceExtend h (src3752 h) ok3752
private def t3760 : Array Src := #[.base (.forbidden [(3,42),(2,192),(1,528)]),.base (.forbidden [(0,42),(2,192),(1,768)]),.base (.forbidden [(0,42),(3,192),(1,768)]),.base (.forbidden [(0,42),(3,192),(2,768)]),.base (.forbidden [(1,42),(2,192),(0,768)]),.base (.forbidden [(1,42),(3,192),(0,768)]),.base (.forbidden [(1,42),(3,192),(2,768)]),.base (.forbidden [(2,42),(1,192),(0,768)])]
private theorem ok3760 : sourceBatch canon pool i pins db 3760 t3760=true := by decide +kernel
theorem src3768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3768 := sourceExtend h (src3760 h) ok3760
private def t3768 : Array Src := #[.base (.forbidden [(2,42),(3,192),(0,768)]),.base (.forbidden [(2,42),(3,192),(1,768)]),.base (.forbidden [(3,42),(1,192),(0,768)]),.base (.forbidden [(3,42),(2,192),(0,768)]),.base (.forbidden [(3,42),(2,192),(1,768)]),.base (.forbidden [(0,42),(2,257),(1,516)]),.base (.forbidden [(0,42),(2,257),(3,516)]),.base (.forbidden [(0,42),(3,257),(2,516)])]
private theorem ok3768 : sourceBatch canon pool i pins db 3768 t3768=true := by decide +kernel
theorem src3776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3776 := sourceExtend h (src3768 h) ok3768
end FiveSorted
