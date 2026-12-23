import FiveSortedSrc97

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6272 : Array Src := #[.base (.forbidden [(0,80),(2,160),(1,514)]),.base (.forbidden [(0,80),(2,160),(3,514)]),.base (.forbidden [(0,80),(3,160),(1,514)]),.base (.forbidden [(0,80),(3,160),(2,514)]),.base (.forbidden [(1,80),(2,160),(0,514)]),.base (.forbidden [(1,80),(2,160),(3,514)]),.base (.forbidden [(1,80),(3,160),(0,514)]),.base (.forbidden [(1,80),(3,160),(2,514)])]
private theorem ok6272 : sourceBatch canon pool i pins db 6272 t6272=true := by decide +kernel
theorem src6280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6280 := sourceExtend h (src6272 h) ok6272
private def t6280 : Array Src := #[.base (.forbidden [(2,80),(1,160),(0,514)]),.base (.forbidden [(3,80),(0,160),(2,514)]),.base (.forbidden [(3,80),(1,160),(0,514)]),.base (.forbidden [(3,80),(1,160),(2,514)]),.base (.forbidden [(3,80),(2,160),(0,514)]),.base (.forbidden [(3,80),(2,160),(1,514)]),.base (.forbidden [(0,80),(1,160),(2,768)]),.base (.forbidden [(0,80),(2,160),(1,768)])]
private theorem ok6280 : sourceBatch canon pool i pins db 6280 t6280=true := by decide +kernel
theorem src6288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6288 := sourceExtend h (src6280 h) ok6280
private def t6288 : Array Src := #[.base (.forbidden [(0,80),(2,160),(3,768)]),.base (.forbidden [(0,80),(3,160),(1,768)]),.base (.forbidden [(0,80),(3,160),(2,768)]),.base (.forbidden [(1,80),(2,160),(0,768)]),.base (.forbidden [(1,80),(2,160),(3,768)]),.base (.forbidden [(1,80),(3,160),(0,768)]),.base (.forbidden [(1,80),(3,160),(2,768)]),.base (.forbidden [(2,80),(0,160),(1,768)])]
private theorem ok6288 : sourceBatch canon pool i pins db 6288 t6288=true := by decide +kernel
theorem src6296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6296 := sourceExtend h (src6288 h) ok6288
private def t6296 : Array Src := #[.base (.forbidden [(2,80),(1,160),(0,768)]),.base (.forbidden [(3,80),(0,160),(1,768)]),.base (.forbidden [(3,80),(1,160),(0,768)]),.base (.forbidden [(3,80),(1,160),(2,768)]),.base (.forbidden [(3,80),(2,160),(0,768)]),.base (.forbidden [(3,80),(2,160),(1,768)]),.base (.forbidden [(0,80),(1,257),(2,516)]),.base (.forbidden [(0,80),(1,257),(3,516)])]
private theorem ok6296 : sourceBatch canon pool i pins db 6296 t6296=true := by decide +kernel
theorem src6304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6304 := sourceExtend h (src6296 h) ok6296
private def t6304 : Array Src := #[.base (.forbidden [(0,80),(2,257),(1,516)]),.base (.forbidden [(0,80),(2,257),(3,516)]),.base (.forbidden [(0,80),(3,257),(1,516)]),.base (.forbidden [(0,80),(3,257),(2,516)]),.base (.forbidden [(1,80),(0,257),(2,516)]),.base (.forbidden [(1,80),(0,257),(3,516)]),.base (.forbidden [(1,80),(2,257),(0,516)]),.base (.forbidden [(1,80),(2,257),(3,516)])]
private theorem ok6304 : sourceBatch canon pool i pins db 6304 t6304=true := by decide +kernel
theorem src6312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6312 := sourceExtend h (src6304 h) ok6304
private def t6312 : Array Src := #[.base (.forbidden [(1,80),(3,257),(0,516)]),.base (.forbidden [(1,80),(3,257),(2,516)]),.base (.forbidden [(2,80),(0,257),(1,516)]),.base (.forbidden [(2,80),(0,257),(3,516)]),.base (.forbidden [(2,80),(1,257),(0,516)]),.base (.forbidden [(2,80),(1,257),(3,516)]),.base (.forbidden [(2,80),(3,257),(0,516)]),.base (.forbidden [(2,80),(3,257),(1,516)])]
private theorem ok6312 : sourceBatch canon pool i pins db 6312 t6312=true := by decide +kernel
theorem src6320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6320 := sourceExtend h (src6312 h) ok6312
private def t6320 : Array Src := #[.base (.forbidden [(3,80),(0,257),(1,516)]),.base (.forbidden [(3,80),(0,257),(2,516)]),.base (.forbidden [(3,80),(1,257),(0,516)]),.base (.forbidden [(3,80),(1,257),(2,516)]),.base (.forbidden [(3,80),(2,257),(0,516)]),.base (.forbidden [(3,80),(2,257),(1,516)]),.base (.forbidden [(0,80),(1,257),(3,640)]),.base (.forbidden [(0,80),(2,257),(3,640)])]
private theorem ok6320 : sourceBatch canon pool i pins db 6320 t6320=true := by decide +kernel
theorem src6328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6328 := sourceExtend h (src6320 h) ok6320
private def t6328 : Array Src := #[.base (.forbidden [(1,80),(0,257),(3,640)]),.base (.forbidden [(1,80),(2,257),(3,640)]),.base (.forbidden [(2,80),(0,257),(3,640)]),.base (.forbidden [(2,80),(1,257),(3,640)]),.base (.forbidden [(0,80),(1,258),(2,544)]),.base (.forbidden [(0,80),(1,258),(3,544)]),.base (.forbidden [(0,80),(2,258),(1,544)]),.base (.forbidden [(0,80),(2,258),(3,544)])]
private theorem ok6328 : sourceBatch canon pool i pins db 6328 t6328=true := by decide +kernel
theorem src6336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6336 := sourceExtend h (src6328 h) ok6328
end FiveSorted
