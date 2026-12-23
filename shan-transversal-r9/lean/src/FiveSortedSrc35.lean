import FiveSortedSrc34

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2240 : Array Src := #[.base (.forbidden [(1,22),(2,136),(0,768)]),.base (.forbidden [(1,22),(2,136),(3,768)]),.base (.forbidden [(1,22),(3,136),(0,768)]),.base (.forbidden [(2,22),(0,136),(1,768)]),.base (.forbidden [(2,22),(0,136),(3,768)]),.base (.forbidden [(2,22),(1,136),(0,768)]),.base (.forbidden [(2,22),(1,136),(3,768)]),.base (.forbidden [(3,22),(0,136),(1,768)])]
private theorem ok2240 : sourceBatch canon pool i pins db 2240 t2240=true := by decide +kernel
theorem src2248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2248 := sourceExtend h (src2240 h) ok2240
private def t2248 : Array Src := #[.base (.forbidden [(3,22),(0,136),(2,768)]),.base (.forbidden [(3,22),(1,136),(0,768)]),.base (.forbidden [(3,22),(1,136),(2,768)]),.base (.forbidden [(3,22),(2,136),(0,768)]),.base (.forbidden [(3,22),(2,136),(1,768)]),.base (.forbidden [(0,22),(1,160),(2,257)]),.base (.forbidden [(0,22),(1,160),(3,257)]),.base (.forbidden [(0,22),(2,160),(1,257)])]
private theorem ok2248 : sourceBatch canon pool i pins db 2248 t2248=true := by decide +kernel
theorem src2256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2256 := sourceExtend h (src2248 h) ok2248
private def t2256 : Array Src := #[.base (.forbidden [(0,22),(2,160),(3,257)]),.base (.forbidden [(0,22),(3,160),(2,257)]),.base (.forbidden [(1,22),(0,160),(3,257)]),.base (.forbidden [(1,22),(2,160),(0,257)]),.base (.forbidden [(1,22),(2,160),(3,257)]),.base (.forbidden [(1,22),(3,160),(0,257)]),.base (.forbidden [(2,22),(1,160),(0,257)]),.base (.forbidden [(2,22),(1,160),(3,257)])]
private theorem ok2256 : sourceBatch canon pool i pins db 2256 t2256=true := by decide +kernel
theorem src2264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2264 := sourceExtend h (src2256 h) ok2256
private def t2264 : Array Src := #[.base (.forbidden [(2,22),(3,160),(0,257)]),.base (.forbidden [(3,22),(1,160),(0,257)]),.base (.forbidden [(3,22),(1,160),(2,257)]),.base (.forbidden [(3,22),(2,160),(0,257)]),.base (.forbidden [(3,22),(2,160),(1,257)]),.base (.forbidden [(0,22),(1,160),(2,264)]),.base (.forbidden [(0,22),(1,160),(3,264)]),.base (.forbidden [(0,22),(2,160),(1,264)])]
private theorem ok2264 : sourceBatch canon pool i pins db 2264 t2264=true := by decide +kernel
theorem src2272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2272 := sourceExtend h (src2264 h) ok2264
private def t2272 : Array Src := #[.base (.forbidden [(0,22),(2,160),(3,264)]),.base (.forbidden [(1,22),(0,160),(3,264)]),.base (.forbidden [(1,22),(2,160),(0,264)]),.base (.forbidden [(1,22),(2,160),(3,264)]),.base (.forbidden [(1,22),(3,160),(0,264)]),.base (.forbidden [(1,22),(3,160),(2,264)]),.base (.forbidden [(2,22),(1,160),(0,264)]),.base (.forbidden [(2,22),(1,160),(3,264)])]
private theorem ok2272 : sourceBatch canon pool i pins db 2272 t2272=true := by decide +kernel
theorem src2280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2280 := sourceExtend h (src2272 h) ok2272
private def t2280 : Array Src := #[.base (.forbidden [(3,22),(1,160),(0,264)]),.base (.forbidden [(3,22),(1,160),(2,264)]),.base (.forbidden [(3,22),(2,160),(0,264)]),.base (.forbidden [(3,22),(2,160),(1,264)]),.base (.forbidden [(0,22),(1,160),(3,320)]),.base (.forbidden [(0,22),(2,160),(1,320)]),.base (.forbidden [(0,22),(2,160),(3,320)]),.base (.forbidden [(0,22),(3,160),(1,320)])]
private theorem ok2280 : sourceBatch canon pool i pins db 2280 t2280=true := by decide +kernel
theorem src2288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2288 := sourceExtend h (src2280 h) ok2280
private def t2288 : Array Src := #[.base (.forbidden [(1,22),(0,160),(3,320)]),.base (.forbidden [(1,22),(2,160),(0,320)]),.base (.forbidden [(1,22),(2,160),(3,320)]),.base (.forbidden [(1,22),(3,160),(2,320)]),.base (.forbidden [(2,22),(0,160),(3,320)]),.base (.forbidden [(2,22),(1,160),(0,320)]),.base (.forbidden [(2,22),(1,160),(3,320)]),.base (.forbidden [(3,22),(1,160),(0,320)])]
private theorem ok2288 : sourceBatch canon pool i pins db 2288 t2288=true := by decide +kernel
theorem src2296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2296 := sourceExtend h (src2288 h) ok2288
private def t2296 : Array Src := #[.base (.forbidden [(3,22),(2,160),(0,320)]),.base (.forbidden [(3,22),(2,160),(1,320)]),.base (.forbidden [(0,22),(1,160),(2,513)]),.base (.forbidden [(0,22),(1,160),(3,513)]),.base (.forbidden [(0,22),(2,160),(1,513)]),.base (.forbidden [(0,22),(2,160),(3,513)]),.base (.forbidden [(0,22),(3,160),(1,513)]),.base (.forbidden [(1,22),(0,160),(2,513)])]
private theorem ok2296 : sourceBatch canon pool i pins db 2296 t2296=true := by decide +kernel
theorem src2304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2304 := sourceExtend h (src2296 h) ok2296
end FiveSorted
