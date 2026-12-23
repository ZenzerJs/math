import FiveSortedSrc35

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2304 : Array Src := #[.base (.forbidden [(1,22),(2,160),(0,513)]),.base (.forbidden [(1,22),(2,160),(3,513)]),.base (.forbidden [(1,22),(3,160),(2,513)]),.base (.forbidden [(2,22),(1,160),(0,513)]),.base (.forbidden [(2,22),(1,160),(3,513)]),.base (.forbidden [(3,22),(1,160),(0,513)]),.base (.forbidden [(3,22),(1,160),(2,513)]),.base (.forbidden [(3,22),(2,160),(0,513)])]
private theorem ok2304 : sourceBatch canon pool i pins db 2304 t2304=true := by decide +kernel
theorem src2312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2312 := sourceExtend h (src2304 h) ok2304
private def t2312 : Array Src := #[.base (.forbidden [(3,22),(2,160),(1,513)]),.base (.forbidden [(0,22),(1,160),(2,520)]),.base (.forbidden [(0,22),(1,160),(3,520)]),.base (.forbidden [(0,22),(2,160),(1,520)]),.base (.forbidden [(0,22),(2,160),(3,520)]),.base (.forbidden [(0,22),(3,160),(1,520)]),.base (.forbidden [(1,22),(0,160),(2,520)]),.base (.forbidden [(1,22),(2,160),(0,520)])]
private theorem ok2312 : sourceBatch canon pool i pins db 2312 t2312=true := by decide +kernel
theorem src2320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2320 := sourceExtend h (src2312 h) ok2312
private def t2320 : Array Src := #[.base (.forbidden [(1,22),(2,160),(3,520)]),.base (.forbidden [(1,22),(3,160),(0,520)]),.base (.forbidden [(1,22),(3,160),(2,520)]),.base (.forbidden [(2,22),(1,160),(0,520)]),.base (.forbidden [(2,22),(1,160),(3,520)]),.base (.forbidden [(3,22),(1,160),(0,520)]),.base (.forbidden [(3,22),(1,160),(2,520)]),.base (.forbidden [(3,22),(2,160),(0,520)])]
private theorem ok2320 : sourceBatch canon pool i pins db 2320 t2320=true := by decide +kernel
theorem src2328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2328 := sourceExtend h (src2320 h) ok2320
private def t2328 : Array Src := #[.base (.forbidden [(3,22),(2,160),(1,520)]),.base (.forbidden [(0,22),(1,160),(2,576)]),.base (.forbidden [(0,22),(1,160),(3,576)]),.base (.forbidden [(0,22),(2,160),(1,576)]),.base (.forbidden [(0,22),(2,160),(3,576)]),.base (.forbidden [(1,22),(0,160),(2,576)]),.base (.forbidden [(1,22),(2,160),(0,576)]),.base (.forbidden [(1,22),(2,160),(3,576)])]
private theorem ok2328 : sourceBatch canon pool i pins db 2328 t2328=true := by decide +kernel
theorem src2336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2336 := sourceExtend h (src2328 h) ok2328
private def t2336 : Array Src := #[.base (.forbidden [(1,22),(3,160),(0,576)]),.base (.forbidden [(1,22),(3,160),(2,576)]),.base (.forbidden [(2,22),(1,160),(0,576)]),.base (.forbidden [(2,22),(1,160),(3,576)]),.base (.forbidden [(3,22),(0,160),(2,576)]),.base (.forbidden [(3,22),(1,160),(0,576)]),.base (.forbidden [(3,22),(1,160),(2,576)]),.base (.forbidden [(3,22),(2,160),(0,576)])]
private theorem ok2336 : sourceBatch canon pool i pins db 2336 t2336=true := by decide +kernel
theorem src2344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2344 := sourceExtend h (src2336 h) ok2336
private def t2344 : Array Src := #[.base (.forbidden [(3,22),(2,160),(1,576)]),.base (.forbidden [(0,22),(1,160),(2,768)]),.base (.forbidden [(0,22),(2,160),(1,768)]),.base (.forbidden [(0,22),(2,160),(3,768)]),.base (.forbidden [(0,22),(3,160),(1,768)]),.base (.forbidden [(1,22),(2,160),(0,768)]),.base (.forbidden [(1,22),(2,160),(3,768)]),.base (.forbidden [(1,22),(3,160),(0,768)])]
private theorem ok2344 : sourceBatch canon pool i pins db 2344 t2344=true := by decide +kernel
theorem src2352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2352 := sourceExtend h (src2344 h) ok2344
private def t2352 : Array Src := #[.base (.forbidden [(2,22),(0,160),(1,768)]),.base (.forbidden [(2,22),(0,160),(3,768)]),.base (.forbidden [(2,22),(1,160),(0,768)]),.base (.forbidden [(2,22),(1,160),(3,768)]),.base (.forbidden [(2,22),(3,160),(0,768)]),.base (.forbidden [(2,22),(3,160),(1,768)]),.base (.forbidden [(3,22),(0,160),(1,768)]),.base (.forbidden [(3,22),(1,160),(0,768)])]
private theorem ok2352 : sourceBatch canon pool i pins db 2352 t2352=true := by decide +kernel
theorem src2360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2360 := sourceExtend h (src2352 h) ok2352
private def t2360 : Array Src := #[.base (.forbidden [(3,22),(1,160),(2,768)]),.base (.forbidden [(3,22),(2,160),(0,768)]),.base (.forbidden [(3,22),(2,160),(1,768)]),.base (.forbidden [(0,22),(1,192),(3,257)]),.base (.forbidden [(0,22),(2,192),(1,257)]),.base (.forbidden [(0,22),(2,192),(3,257)]),.base (.forbidden [(0,22),(3,192),(1,257)]),.base (.forbidden [(0,22),(3,192),(2,257)])]
private theorem ok2360 : sourceBatch canon pool i pins db 2360 t2360=true := by decide +kernel
theorem src2368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2368 := sourceExtend h (src2360 h) ok2360
end FiveSorted
