import FiveSortedSrc96

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6208 : Array Src := #[.base (.forbidden [(2,80),(0,132),(1,257)]),.base (.forbidden [(2,80),(0,132),(3,257)]),.base (.forbidden [(2,80),(1,132),(0,257)]),.base (.forbidden [(2,80),(1,132),(3,257)]),.base (.forbidden [(3,80),(0,132),(1,257)]),.base (.forbidden [(3,80),(0,132),(2,257)]),.base (.forbidden [(3,80),(1,132),(0,257)]),.base (.forbidden [(3,80),(1,132),(2,257)])]
private theorem ok6208 : sourceBatch canon pool i pins db 6208 t6208=true := by decide +kernel
theorem src6216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6216 := sourceExtend h (src6208 h) ok6208
private def t6216 : Array Src := #[.base (.forbidden [(3,80),(2,132),(1,257)]),.base (.forbidden [(0,80),(1,132),(2,513)]),.base (.forbidden [(0,80),(1,132),(3,513)]),.base (.forbidden [(0,80),(2,132),(1,513)]),.base (.forbidden [(0,80),(2,132),(3,513)]),.base (.forbidden [(0,80),(3,132),(1,513)]),.base (.forbidden [(1,80),(0,132),(2,513)]),.base (.forbidden [(1,80),(0,132),(3,513)])]
private theorem ok6216 : sourceBatch canon pool i pins db 6216 t6216=true := by decide +kernel
theorem src6224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6224 := sourceExtend h (src6216 h) ok6216
private def t6224 : Array Src := #[.base (.forbidden [(1,80),(2,132),(3,513)]),.base (.forbidden [(2,80),(0,132),(1,513)]),.base (.forbidden [(2,80),(0,132),(3,513)]),.base (.forbidden [(2,80),(1,132),(0,513)]),.base (.forbidden [(2,80),(1,132),(3,513)]),.base (.forbidden [(3,80),(0,132),(1,513)]),.base (.forbidden [(3,80),(0,132),(2,513)]),.base (.forbidden [(3,80),(1,132),(0,513)])]
private theorem ok6224 : sourceBatch canon pool i pins db 6224 t6224=true := by decide +kernel
theorem src6232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6232 := sourceExtend h (src6224 h) ok6224
private def t6232 : Array Src := #[.base (.forbidden [(3,80),(1,132),(2,513)]),.base (.forbidden [(3,80),(2,132),(1,513)]),.base (.forbidden [(0,80),(1,132),(2,768)]),.base (.forbidden [(0,80),(1,132),(3,768)]),.base (.forbidden [(0,80),(2,132),(1,768)]),.base (.forbidden [(0,80),(2,132),(3,768)]),.base (.forbidden [(1,80),(0,132),(2,768)]),.base (.forbidden [(1,80),(0,132),(3,768)])]
private theorem ok6232 : sourceBatch canon pool i pins db 6232 t6232=true := by decide +kernel
theorem src6240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6240 := sourceExtend h (src6232 h) ok6232
private def t6240 : Array Src := #[.base (.forbidden [(1,80),(2,132),(0,768)]),.base (.forbidden [(1,80),(2,132),(3,768)]),.base (.forbidden [(2,80),(0,132),(1,768)]),.base (.forbidden [(2,80),(0,132),(3,768)]),.base (.forbidden [(2,80),(1,132),(0,768)]),.base (.forbidden [(2,80),(1,132),(3,768)]),.base (.forbidden [(3,80),(0,132),(1,768)]),.base (.forbidden [(3,80),(0,132),(2,768)])]
private theorem ok6240 : sourceBatch canon pool i pins db 6240 t6240=true := by decide +kernel
theorem src6248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6248 := sourceExtend h (src6240 h) ok6240
private def t6248 : Array Src := #[.base (.forbidden [(3,80),(1,132),(0,768)]),.base (.forbidden [(3,80),(1,132),(2,768)]),.base (.forbidden [(3,80),(2,132),(0,768)]),.base (.forbidden [(3,80),(2,132),(1,768)]),.base (.forbidden [(0,80),(1,160),(2,258)]),.base (.forbidden [(0,80),(1,160),(3,258)]),.base (.forbidden [(0,80),(2,160),(1,258)]),.base (.forbidden [(0,80),(2,160),(3,258)])]
private theorem ok6248 : sourceBatch canon pool i pins db 6248 t6248=true := by decide +kernel
theorem src6256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6256 := sourceExtend h (src6248 h) ok6248
private def t6256 : Array Src := #[.base (.forbidden [(0,80),(3,160),(1,258)]),.base (.forbidden [(0,80),(3,160),(2,258)]),.base (.forbidden [(1,80),(2,160),(0,258)]),.base (.forbidden [(1,80),(2,160),(3,258)]),.base (.forbidden [(1,80),(3,160),(0,258)]),.base (.forbidden [(1,80),(3,160),(2,258)]),.base (.forbidden [(2,80),(1,160),(0,258)]),.base (.forbidden [(2,80),(1,160),(3,258)])]
private theorem ok6256 : sourceBatch canon pool i pins db 6256 t6256=true := by decide +kernel
theorem src6264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6264 := sourceExtend h (src6256 h) ok6256
private def t6264 : Array Src := #[.base (.forbidden [(2,80),(3,160),(0,258)]),.base (.forbidden [(3,80),(0,160),(1,258)]),.base (.forbidden [(3,80),(1,160),(0,258)]),.base (.forbidden [(3,80),(1,160),(2,258)]),.base (.forbidden [(3,80),(2,160),(0,258)]),.base (.forbidden [(3,80),(2,160),(1,258)]),.base (.forbidden [(0,80),(1,160),(2,514)]),.base (.forbidden [(0,80),(1,160),(3,514)])]
private theorem ok6264 : sourceBatch canon pool i pins db 6264 t6264=true := by decide +kernel
theorem src6272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6272 := sourceExtend h (src6264 h) ok6264
end FiveSorted
