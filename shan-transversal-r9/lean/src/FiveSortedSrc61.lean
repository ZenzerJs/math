import FiveSortedSrc60

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3904 : Array Src := #[.base (.forbidden [(1,42),(0,320),(2,516)]),.base (.forbidden [(1,42),(0,320),(3,516)]),.base (.forbidden [(1,42),(3,320),(0,516)]),.base (.forbidden [(1,42),(3,320),(2,516)]),.base (.forbidden [(2,42),(0,320),(3,516)]),.base (.forbidden [(2,42),(1,320),(0,516)]),.base (.forbidden [(2,42),(1,320),(3,516)]),.base (.forbidden [(2,42),(3,320),(0,516)])]
private theorem ok3904 : sourceBatch canon pool i pins db 3904 t3904=true := by decide +kernel
theorem src3912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3912 := sourceExtend h (src3904 h) ok3904
private def t3912 : Array Src := #[.base (.forbidden [(2,42),(3,320),(1,516)]),.base (.forbidden [(3,42),(0,320),(1,516)]),.base (.forbidden [(3,42),(0,320),(2,516)]),.base (.forbidden [(3,42),(1,320),(0,516)]),.base (.forbidden [(3,42),(1,320),(2,516)]),.base (.forbidden [(3,42),(2,320),(0,516)]),.base (.forbidden [(0,42),(3,320),(2,528)]),.base (.forbidden [(1,42),(0,320),(2,528)])]
private theorem ok3912 : sourceBatch canon pool i pins db 3912 t3912=true := by decide +kernel
theorem src3920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3920 := sourceExtend h (src3912 h) ok3912
private def t3920 : Array Src := #[.base (.forbidden [(1,42),(2,320),(3,528)]),.base (.forbidden [(1,42),(3,320),(2,528)]),.base (.forbidden [(2,42),(0,320),(1,528)]),.base (.forbidden [(2,42),(0,320),(3,528)]),.base (.forbidden [(2,42),(1,320),(3,528)]),.base (.forbidden [(2,42),(3,320),(0,528)]),.base (.forbidden [(2,42),(3,320),(1,528)]),.base (.forbidden [(3,42),(0,320),(1,528)])]
private theorem ok3920 : sourceBatch canon pool i pins db 3920 t3920=true := by decide +kernel
theorem src3928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3928 := sourceExtend h (src3920 h) ok3920
private def t3928 : Array Src := #[.base (.forbidden [(3,42),(0,320),(2,528)]),.base (.forbidden [(3,42),(1,320),(2,528)]),.base (.forbidden [(3,42),(2,320),(0,528)]),.base (.forbidden [(0,42),(1,320),(3,640)]),.base (.forbidden [(0,42),(2,320),(3,640)]),.base (.forbidden [(1,42),(0,320),(3,640)]),.base (.forbidden [(1,42),(2,320),(3,640)]),.base (.forbidden [(2,42),(0,320),(3,640)])]
private theorem ok3928 : sourceBatch canon pool i pins db 3928 t3928=true := by decide +kernel
theorem src3936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3936 := sourceExtend h (src3928 h) ok3928
private def t3936 : Array Src := #[.base (.forbidden [(2,42),(1,320),(3,640)]),.base (.forbidden [(0,42),(2,384),(1,513)]),.base (.forbidden [(0,42),(3,384),(1,513)]),.base (.forbidden [(0,42),(3,384),(2,513)]),.base (.forbidden [(1,42),(2,384),(0,513)]),.base (.forbidden [(1,42),(3,384),(0,513)]),.base (.forbidden [(1,42),(3,384),(2,513)]),.base (.forbidden [(2,42),(3,384),(0,513)])]
private theorem ok3936 : sourceBatch canon pool i pins db 3936 t3936=true := by decide +kernel
theorem src3944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3944 := sourceExtend h (src3936 h) ok3936
private def t3944 : Array Src := #[.base (.forbidden [(2,42),(3,384),(1,513)]),.base (.forbidden [(3,42),(2,384),(0,513)]),.base (.forbidden [(3,42),(2,384),(1,513)]),.base (.forbidden [(0,42),(2,384),(1,516)]),.base (.forbidden [(0,42),(3,384),(1,516)]),.base (.forbidden [(0,42),(3,384),(2,516)]),.base (.forbidden [(1,42),(2,384),(0,516)]),.base (.forbidden [(1,42),(3,384),(0,516)])]
private theorem ok3944 : sourceBatch canon pool i pins db 3944 t3944=true := by decide +kernel
theorem src3952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3952 := sourceExtend h (src3944 h) ok3944
private def t3952 : Array Src := #[.base (.forbidden [(1,42),(3,384),(2,516)]),.base (.forbidden [(2,42),(3,384),(0,516)]),.base (.forbidden [(2,42),(3,384),(1,516)]),.base (.forbidden [(3,42),(2,384),(0,516)]),.base (.forbidden [(3,42),(2,384),(1,516)]),.base (.forbidden [(0,42),(2,384),(1,528)]),.base (.forbidden [(0,42),(3,384),(1,528)]),.base (.forbidden [(0,42),(3,384),(2,528)])]
private theorem ok3952 : sourceBatch canon pool i pins db 3952 t3952=true := by decide +kernel
theorem src3960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3960 := sourceExtend h (src3952 h) ok3952
private def t3960 : Array Src := #[.base (.forbidden [(1,42),(2,384),(0,528)]),.base (.forbidden [(1,42),(3,384),(0,528)]),.base (.forbidden [(1,42),(3,384),(2,528)]),.base (.forbidden [(2,42),(3,384),(0,528)]),.base (.forbidden [(2,42),(3,384),(1,528)]),.base (.forbidden [(3,42),(2,384),(0,528)]),.base (.forbidden [(3,42),(2,384),(1,528)]),.base (.forbidden [(0,42),(2,384),(1,576)])]
private theorem ok3960 : sourceBatch canon pool i pins db 3960 t3960=true := by decide +kernel
theorem src3968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3968 := sourceExtend h (src3960 h) ok3960
end FiveSorted
