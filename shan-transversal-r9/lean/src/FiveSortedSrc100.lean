import FiveSortedSrc99

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6400 : Array Src := #[.base (.forbidden [(1,80),(3,288),(0,514)]),.base (.forbidden [(1,80),(3,288),(2,514)]),.base (.forbidden [(2,80),(0,288),(3,514)]),.base (.forbidden [(2,80),(1,288),(0,514)]),.base (.forbidden [(2,80),(1,288),(3,514)]),.base (.forbidden [(2,80),(3,288),(0,514)]),.base (.forbidden [(2,80),(3,288),(1,514)]),.base (.forbidden [(3,80),(0,288),(1,514)])]
private theorem ok6400 : sourceBatch canon pool i pins db 6400 t6400=true := by decide +kernel
theorem src6408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6408 := sourceExtend h (src6400 h) ok6400
private def t6408 : Array Src := #[.base (.forbidden [(3,80),(0,288),(2,514)]),.base (.forbidden [(3,80),(1,288),(0,514)]),.base (.forbidden [(3,80),(1,288),(2,514)]),.base (.forbidden [(3,80),(2,288),(0,514)]),.base (.forbidden [(3,80),(2,288),(1,514)]),.base (.forbidden [(0,80),(1,288),(3,640)]),.base (.forbidden [(0,80),(2,288),(3,640)]),.base (.forbidden [(1,80),(0,288),(3,640)])]
private theorem ok6408 : sourceBatch canon pool i pins db 6408 t6408=true := by decide +kernel
theorem src6416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6416 := sourceExtend h (src6408 h) ok6408
private def t6416 : Array Src := #[.base (.forbidden [(1,80),(2,288),(3,640)]),.base (.forbidden [(2,80),(0,288),(3,640)]),.base (.forbidden [(2,80),(1,288),(3,640)]),.base (.forbidden [(0,80),(2,384),(1,513)]),.base (.forbidden [(0,80),(3,384),(1,513)]),.base (.forbidden [(0,80),(3,384),(2,513)]),.base (.forbidden [(1,80),(2,384),(0,513)]),.base (.forbidden [(1,80),(2,384),(3,513)])]
private theorem ok6416 : sourceBatch canon pool i pins db 6416 t6416=true := by decide +kernel
theorem src6424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6424 := sourceExtend h (src6416 h) ok6416
private def t6424 : Array Src := #[.base (.forbidden [(1,80),(3,384),(0,513)]),.base (.forbidden [(1,80),(3,384),(2,513)]),.base (.forbidden [(2,80),(3,384),(0,513)]),.base (.forbidden [(2,80),(3,384),(1,513)]),.base (.forbidden [(3,80),(2,384),(0,513)]),.base (.forbidden [(3,80),(2,384),(1,513)]),.base (.forbidden [(0,80),(2,384),(1,514)]),.base (.forbidden [(0,80),(3,384),(1,514)])]
private theorem ok6424 : sourceBatch canon pool i pins db 6424 t6424=true := by decide +kernel
theorem src6432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6432 := sourceExtend h (src6424 h) ok6424
private def t6432 : Array Src := #[.base (.forbidden [(0,80),(3,384),(2,514)]),.base (.forbidden [(1,80),(2,384),(0,514)]),.base (.forbidden [(1,80),(2,384),(3,514)]),.base (.forbidden [(1,80),(3,384),(0,514)]),.base (.forbidden [(1,80),(3,384),(2,514)]),.base (.forbidden [(2,80),(3,384),(0,514)]),.base (.forbidden [(2,80),(3,384),(1,514)]),.base (.forbidden [(3,80),(2,384),(0,514)])]
private theorem ok6432 : sourceBatch canon pool i pins db 6432 t6432=true := by decide +kernel
theorem src6440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6440 := sourceExtend h (src6432 h) ok6432
private def t6440 : Array Src := #[.base (.forbidden [(3,80),(2,384),(1,514)]),.base (.forbidden [(0,80),(2,384),(1,516)]),.base (.forbidden [(0,80),(2,384),(3,516)]),.base (.forbidden [(0,80),(3,384),(1,516)]),.base (.forbidden [(0,80),(3,384),(2,516)]),.base (.forbidden [(1,80),(2,384),(0,516)]),.base (.forbidden [(1,80),(3,384),(0,516)]),.base (.forbidden [(1,80),(3,384),(2,516)])]
private theorem ok6440 : sourceBatch canon pool i pins db 6440 t6440=true := by decide +kernel
theorem src6448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6448 := sourceExtend h (src6440 h) ok6440
private def t6448 : Array Src := #[.base (.forbidden [(2,80),(3,384),(0,516)]),.base (.forbidden [(2,80),(3,384),(1,516)]),.base (.forbidden [(3,80),(2,384),(0,516)]),.base (.forbidden [(3,80),(2,384),(1,516)]),.base (.forbidden [(0,80),(2,384),(1,544)]),.base (.forbidden [(0,80),(3,384),(1,544)]),.base (.forbidden [(0,80),(3,384),(2,544)]),.base (.forbidden [(1,80),(2,384),(0,544)])]
private theorem ok6448 : sourceBatch canon pool i pins db 6448 t6448=true := by decide +kernel
theorem src6456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6456 := sourceExtend h (src6448 h) ok6448
private def t6456 : Array Src := #[.base (.forbidden [(1,80),(3,384),(0,544)]),.base (.forbidden [(1,80),(3,384),(2,544)]),.base (.forbidden [(2,80),(3,384),(0,544)]),.base (.forbidden [(2,80),(3,384),(1,544)]),.base (.forbidden [(3,80),(2,384),(0,544)]),.base (.forbidden [(3,80),(2,384),(1,544)]),.base (.forbidden [(1,96),(0,129),(2,264)]),.base (.forbidden [(1,96),(0,129),(3,264)])]
private theorem ok6456 : sourceBatch canon pool i pins db 6456 t6456=true := by decide +kernel
theorem src6464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6464 := sourceExtend h (src6456 h) ok6456
end FiveSorted
