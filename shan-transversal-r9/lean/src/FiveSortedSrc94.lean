import FiveSortedSrc93

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6016 : Array Src := #[.base (.forbidden [(0,72),(3,258),(1,516)]),.base (.forbidden [(0,72),(3,258),(2,516)]),.base (.forbidden [(1,72),(0,258),(2,516)]),.base (.forbidden [(1,72),(0,258),(3,516)]),.base (.forbidden [(1,72),(2,258),(0,516)]),.base (.forbidden [(1,72),(2,258),(3,516)]),.base (.forbidden [(1,72),(3,258),(0,516)]),.base (.forbidden [(1,72),(3,258),(2,516)])]
private theorem ok6016 : sourceBatch canon pool i pins db 6016 t6016=true := by decide +kernel
theorem src6024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6024 := sourceExtend h (src6016 h) ok6016
private def t6024 : Array Src := #[.base (.forbidden [(2,72),(0,258),(1,516)]),.base (.forbidden [(2,72),(0,258),(3,516)]),.base (.forbidden [(2,72),(1,258),(0,516)]),.base (.forbidden [(2,72),(1,258),(3,516)]),.base (.forbidden [(2,72),(3,258),(0,516)]),.base (.forbidden [(2,72),(3,258),(1,516)]),.base (.forbidden [(3,72),(0,258),(1,516)]),.base (.forbidden [(3,72),(0,258),(2,516)])]
private theorem ok6024 : sourceBatch canon pool i pins db 6024 t6024=true := by decide +kernel
theorem src6032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6032 := sourceExtend h (src6024 h) ok6024
private def t6032 : Array Src := #[.base (.forbidden [(3,72),(1,258),(0,516)]),.base (.forbidden [(3,72),(1,258),(2,516)]),.base (.forbidden [(3,72),(2,258),(0,516)]),.base (.forbidden [(3,72),(2,258),(1,516)]),.base (.forbidden [(0,72),(1,258),(3,640)]),.base (.forbidden [(0,72),(2,258),(3,640)]),.base (.forbidden [(1,72),(0,258),(3,640)]),.base (.forbidden [(1,72),(2,258),(3,640)])]
private theorem ok6032 : sourceBatch canon pool i pins db 6032 t6032=true := by decide +kernel
theorem src6040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6040 := sourceExtend h (src6032 h) ok6032
private def t6040 : Array Src := #[.base (.forbidden [(2,72),(0,258),(3,640)]),.base (.forbidden [(2,72),(1,258),(3,640)]),.base (.forbidden [(0,72),(1,260),(2,514)]),.base (.forbidden [(0,72),(1,260),(3,514)]),.base (.forbidden [(0,72),(2,260),(1,514)]),.base (.forbidden [(0,72),(2,260),(3,514)]),.base (.forbidden [(0,72),(3,260),(1,514)]),.base (.forbidden [(0,72),(3,260),(2,514)])]
private theorem ok6040 : sourceBatch canon pool i pins db 6040 t6040=true := by decide +kernel
theorem src6048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6048 := sourceExtend h (src6040 h) ok6040
private def t6048 : Array Src := #[.base (.forbidden [(1,72),(0,260),(2,514)]),.base (.forbidden [(1,72),(0,260),(3,514)]),.base (.forbidden [(1,72),(2,260),(3,514)]),.base (.forbidden [(1,72),(3,260),(0,514)]),.base (.forbidden [(1,72),(3,260),(2,514)]),.base (.forbidden [(2,72),(0,260),(1,514)]),.base (.forbidden [(2,72),(0,260),(3,514)]),.base (.forbidden [(2,72),(1,260),(0,514)])]
private theorem ok6048 : sourceBatch canon pool i pins db 6048 t6048=true := by decide +kernel
theorem src6056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6056 := sourceExtend h (src6048 h) ok6048
private def t6056 : Array Src := #[.base (.forbidden [(2,72),(1,260),(3,514)]),.base (.forbidden [(2,72),(3,260),(0,514)]),.base (.forbidden [(2,72),(3,260),(1,514)]),.base (.forbidden [(3,72),(0,260),(1,514)]),.base (.forbidden [(3,72),(0,260),(2,514)]),.base (.forbidden [(3,72),(1,260),(0,514)]),.base (.forbidden [(3,72),(1,260),(2,514)]),.base (.forbidden [(3,72),(2,260),(0,514)])]
private theorem ok6056 : sourceBatch canon pool i pins db 6056 t6056=true := by decide +kernel
theorem src6064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6064 := sourceExtend h (src6056 h) ok6056
private def t6064 : Array Src := #[.base (.forbidden [(3,72),(2,260),(1,514)]),.base (.forbidden [(0,72),(1,260),(3,640)]),.base (.forbidden [(0,72),(2,260),(3,640)]),.base (.forbidden [(1,72),(0,260),(3,640)]),.base (.forbidden [(1,72),(2,260),(3,640)]),.base (.forbidden [(2,72),(0,260),(3,640)]),.base (.forbidden [(2,72),(1,260),(3,640)]),.base (.forbidden [(0,72),(1,288),(2,513)])]
private theorem ok6064 : sourceBatch canon pool i pins db 6064 t6064=true := by decide +kernel
theorem src6072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6072 := sourceExtend h (src6064 h) ok6064
private def t6072 : Array Src := #[.base (.forbidden [(0,72),(1,288),(3,513)]),.base (.forbidden [(0,72),(2,288),(1,513)]),.base (.forbidden [(0,72),(2,288),(3,513)]),.base (.forbidden [(0,72),(3,288),(1,513)]),.base (.forbidden [(0,72),(3,288),(2,513)]),.base (.forbidden [(1,72),(0,288),(2,513)]),.base (.forbidden [(1,72),(0,288),(3,513)]),.base (.forbidden [(1,72),(2,288),(0,513)])]
private theorem ok6072 : sourceBatch canon pool i pins db 6072 t6072=true := by decide +kernel
theorem src6080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6080 := sourceExtend h (src6072 h) ok6072
end FiveSorted
