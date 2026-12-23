import FiveSortedSrc94

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6080 : Array Src := #[.base (.forbidden [(1,72),(2,288),(3,513)]),.base (.forbidden [(1,72),(3,288),(0,513)]),.base (.forbidden [(1,72),(3,288),(2,513)]),.base (.forbidden [(2,72),(0,288),(1,513)]),.base (.forbidden [(2,72),(0,288),(3,513)]),.base (.forbidden [(2,72),(1,288),(0,513)]),.base (.forbidden [(2,72),(1,288),(3,513)]),.base (.forbidden [(2,72),(3,288),(0,513)])]
private theorem ok6080 : sourceBatch canon pool i pins db 6080 t6080=true := by decide +kernel
theorem src6088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6088 := sourceExtend h (src6080 h) ok6080
private def t6088 : Array Src := #[.base (.forbidden [(2,72),(3,288),(1,513)]),.base (.forbidden [(3,72),(0,288),(1,513)]),.base (.forbidden [(3,72),(0,288),(2,513)]),.base (.forbidden [(3,72),(1,288),(0,513)]),.base (.forbidden [(3,72),(1,288),(2,513)]),.base (.forbidden [(3,72),(2,288),(0,513)]),.base (.forbidden [(3,72),(2,288),(1,513)]),.base (.forbidden [(0,72),(1,288),(3,640)])]
private theorem ok6088 : sourceBatch canon pool i pins db 6088 t6088=true := by decide +kernel
theorem src6096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6096 := sourceExtend h (src6088 h) ok6088
private def t6096 : Array Src := #[.base (.forbidden [(0,72),(2,288),(3,640)]),.base (.forbidden [(1,72),(0,288),(3,640)]),.base (.forbidden [(1,72),(2,288),(3,640)]),.base (.forbidden [(2,72),(0,288),(3,640)]),.base (.forbidden [(2,72),(1,288),(3,640)]),.base (.forbidden [(0,72),(2,384),(1,513)]),.base (.forbidden [(0,72),(2,384),(3,513)]),.base (.forbidden [(0,72),(3,384),(1,513)])]
private theorem ok6096 : sourceBatch canon pool i pins db 6096 t6096=true := by decide +kernel
theorem src6104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6104 := sourceExtend h (src6096 h) ok6096
private def t6104 : Array Src := #[.base (.forbidden [(0,72),(3,384),(2,513)]),.base (.forbidden [(1,72),(2,384),(0,513)]),.base (.forbidden [(1,72),(3,384),(0,513)]),.base (.forbidden [(1,72),(3,384),(2,513)]),.base (.forbidden [(2,72),(3,384),(0,513)]),.base (.forbidden [(2,72),(3,384),(1,513)]),.base (.forbidden [(3,72),(2,384),(0,513)]),.base (.forbidden [(3,72),(2,384),(1,513)])]
private theorem ok6104 : sourceBatch canon pool i pins db 6104 t6104=true := by decide +kernel
theorem src6112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6112 := sourceExtend h (src6104 h) ok6104
private def t6112 : Array Src := #[.base (.forbidden [(0,72),(2,384),(1,514)]),.base (.forbidden [(0,72),(2,384),(3,514)]),.base (.forbidden [(0,72),(3,384),(1,514)]),.base (.forbidden [(0,72),(3,384),(2,514)]),.base (.forbidden [(1,72),(2,384),(0,514)]),.base (.forbidden [(1,72),(3,384),(0,514)]),.base (.forbidden [(1,72),(3,384),(2,514)]),.base (.forbidden [(2,72),(3,384),(0,514)])]
private theorem ok6112 : sourceBatch canon pool i pins db 6112 t6112=true := by decide +kernel
theorem src6120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6120 := sourceExtend h (src6112 h) ok6112
private def t6120 : Array Src := #[.base (.forbidden [(2,72),(3,384),(1,514)]),.base (.forbidden [(3,72),(2,384),(0,514)]),.base (.forbidden [(3,72),(2,384),(1,514)]),.base (.forbidden [(0,72),(2,384),(1,516)]),.base (.forbidden [(0,72),(2,384),(3,516)]),.base (.forbidden [(0,72),(3,384),(1,516)]),.base (.forbidden [(0,72),(3,384),(2,516)]),.base (.forbidden [(1,72),(2,384),(0,516)])]
private theorem ok6120 : sourceBatch canon pool i pins db 6120 t6120=true := by decide +kernel
theorem src6128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6128 := sourceExtend h (src6120 h) ok6120
private def t6128 : Array Src := #[.base (.forbidden [(1,72),(2,384),(3,516)]),.base (.forbidden [(1,72),(3,384),(0,516)]),.base (.forbidden [(1,72),(3,384),(2,516)]),.base (.forbidden [(2,72),(3,384),(0,516)]),.base (.forbidden [(2,72),(3,384),(1,516)]),.base (.forbidden [(3,72),(2,384),(0,516)]),.base (.forbidden [(3,72),(2,384),(1,516)]),.base (.forbidden [(0,72),(2,384),(1,544)])]
private theorem ok6128 : sourceBatch canon pool i pins db 6128 t6128=true := by decide +kernel
theorem src6136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6136 := sourceExtend h (src6128 h) ok6128
private def t6136 : Array Src := #[.base (.forbidden [(0,72),(2,384),(3,544)]),.base (.forbidden [(0,72),(3,384),(1,544)]),.base (.forbidden [(0,72),(3,384),(2,544)]),.base (.forbidden [(1,72),(2,384),(0,544)]),.base (.forbidden [(1,72),(2,384),(3,544)]),.base (.forbidden [(1,72),(3,384),(0,544)]),.base (.forbidden [(1,72),(3,384),(2,544)]),.base (.forbidden [(2,72),(3,384),(0,544)])]
private theorem ok6136 : sourceBatch canon pool i pins db 6136 t6136=true := by decide +kernel
theorem src6144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6144 := sourceExtend h (src6136 h) ok6136
end FiveSorted
