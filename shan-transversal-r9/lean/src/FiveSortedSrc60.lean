import FiveSortedSrc59

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3840 : Array Src := #[.base (.forbidden [(3,42),(1,260),(0,576)]),.base (.forbidden [(3,42),(1,260),(2,576)]),.base (.forbidden [(3,42),(2,260),(0,576)]),.base (.forbidden [(3,42),(2,260),(1,576)]),.base (.forbidden [(0,42),(1,260),(3,640)]),.base (.forbidden [(0,42),(2,260),(3,640)]),.base (.forbidden [(1,42),(0,260),(3,640)]),.base (.forbidden [(1,42),(2,260),(3,640)])]
private theorem ok3840 : sourceBatch canon pool i pins db 3840 t3840=true := by decide +kernel
theorem src3848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3848 := sourceExtend h (src3840 h) ok3840
private def t3848 : Array Src := #[.base (.forbidden [(2,42),(0,260),(3,640)]),.base (.forbidden [(2,42),(1,260),(3,640)]),.base (.forbidden [(0,42),(1,272),(3,513)]),.base (.forbidden [(0,42),(3,272),(2,513)]),.base (.forbidden [(1,42),(2,272),(0,513)]),.base (.forbidden [(1,42),(3,272),(2,513)]),.base (.forbidden [(2,42),(0,272),(3,513)]),.base (.forbidden [(2,42),(3,272),(0,513)])]
private theorem ok3848 : sourceBatch canon pool i pins db 3848 t3848=true := by decide +kernel
theorem src3856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3856 := sourceExtend h (src3848 h) ok3848
private def t3856 : Array Src := #[.base (.forbidden [(3,42),(0,272),(2,513)]),.base (.forbidden [(3,42),(2,272),(0,513)]),.base (.forbidden [(0,42),(1,272),(2,516)]),.base (.forbidden [(1,42),(0,272),(2,516)]),.base (.forbidden [(1,42),(2,272),(0,516)]),.base (.forbidden [(1,42),(3,272),(2,516)]),.base (.forbidden [(2,42),(0,272),(1,516)]),.base (.forbidden [(2,42),(1,272),(0,516)])]
private theorem ok3856 : sourceBatch canon pool i pins db 3856 t3856=true := by decide +kernel
theorem src3864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3864 := sourceExtend h (src3856 h) ok3856
private def t3864 : Array Src := #[.base (.forbidden [(2,42),(1,272),(3,516)]),.base (.forbidden [(2,42),(3,272),(1,516)]),.base (.forbidden [(3,42),(1,272),(0,516)]),.base (.forbidden [(3,42),(1,272),(2,516)]),.base (.forbidden [(0,42),(3,272),(2,576)]),.base (.forbidden [(1,42),(0,272),(2,576)]),.base (.forbidden [(1,42),(0,272),(3,576)]),.base (.forbidden [(1,42),(3,272),(2,576)])]
private theorem ok3864 : sourceBatch canon pool i pins db 3864 t3864=true := by decide +kernel
theorem src3872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3872 := sourceExtend h (src3864 h) ok3864
private def t3872 : Array Src := #[.base (.forbidden [(2,42),(0,272),(1,576)]),.base (.forbidden [(2,42),(1,272),(0,576)]),.base (.forbidden [(2,42),(1,272),(3,576)]),.base (.forbidden [(2,42),(3,272),(0,576)]),.base (.forbidden [(2,42),(3,272),(1,576)]),.base (.forbidden [(3,42),(0,272),(2,576)]),.base (.forbidden [(3,42),(1,272),(0,576)]),.base (.forbidden [(3,42),(1,272),(2,576)])]
private theorem ok3872 : sourceBatch canon pool i pins db 3872 t3872=true := by decide +kernel
theorem src3880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3880 := sourceExtend h (src3872 h) ok3872
private def t3880 : Array Src := #[.base (.forbidden [(3,42),(2,272),(0,576)]),.base (.forbidden [(3,42),(2,272),(1,576)]),.base (.forbidden [(0,42),(1,272),(3,640)]),.base (.forbidden [(0,42),(2,272),(3,640)]),.base (.forbidden [(1,42),(0,272),(3,640)]),.base (.forbidden [(1,42),(2,272),(3,640)]),.base (.forbidden [(2,42),(0,272),(3,640)]),.base (.forbidden [(2,42),(1,272),(3,640)])]
private theorem ok3880 : sourceBatch canon pool i pins db 3880 t3880=true := by decide +kernel
theorem src3888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3888 := sourceExtend h (src3880 h) ok3880
private def t3888 : Array Src := #[.base (.forbidden [(0,42),(1,320),(3,513)]),.base (.forbidden [(0,42),(2,320),(1,513)]),.base (.forbidden [(0,42),(3,320),(2,513)]),.base (.forbidden [(1,42),(3,320),(0,513)]),.base (.forbidden [(2,42),(0,320),(3,513)]),.base (.forbidden [(2,42),(1,320),(0,513)]),.base (.forbidden [(2,42),(1,320),(3,513)]),.base (.forbidden [(2,42),(3,320),(0,513)])]
private theorem ok3888 : sourceBatch canon pool i pins db 3888 t3888=true := by decide +kernel
theorem src3896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3896 := sourceExtend h (src3888 h) ok3888
private def t3896 : Array Src := #[.base (.forbidden [(2,42),(3,320),(1,513)]),.base (.forbidden [(3,42),(0,320),(1,513)]),.base (.forbidden [(3,42),(0,320),(2,513)]),.base (.forbidden [(3,42),(1,320),(0,513)]),.base (.forbidden [(3,42),(1,320),(2,513)]),.base (.forbidden [(3,42),(2,320),(1,513)]),.base (.forbidden [(0,42),(1,320),(3,516)]),.base (.forbidden [(0,42),(3,320),(2,516)])]
private theorem ok3896 : sourceBatch canon pool i pins db 3896 t3896=true := by decide +kernel
theorem src3904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3904 := sourceExtend h (src3896 h) ok3896
end FiveSorted
