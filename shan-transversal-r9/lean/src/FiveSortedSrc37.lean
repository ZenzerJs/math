import FiveSortedSrc36

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2368 : Array Src := #[.base (.forbidden [(1,22),(2,192),(0,257)]),.base (.forbidden [(1,22),(2,192),(3,257)]),.base (.forbidden [(1,22),(3,192),(0,257)]),.base (.forbidden [(1,22),(3,192),(2,257)]),.base (.forbidden [(2,22),(1,192),(0,257)]),.base (.forbidden [(2,22),(3,192),(0,257)]),.base (.forbidden [(2,22),(3,192),(1,257)]),.base (.forbidden [(3,22),(2,192),(0,257)])]
private theorem ok2368 : sourceBatch canon pool i pins db 2368 t2368=true := by decide +kernel
theorem src2376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2376 := sourceExtend h (src2368 h) ok2368
private def t2376 : Array Src := #[.base (.forbidden [(3,22),(2,192),(1,257)]),.base (.forbidden [(0,22),(1,192),(3,264)]),.base (.forbidden [(0,22),(2,192),(1,264)]),.base (.forbidden [(0,22),(2,192),(3,264)]),.base (.forbidden [(0,22),(3,192),(1,264)]),.base (.forbidden [(0,22),(3,192),(2,264)]),.base (.forbidden [(1,22),(2,192),(0,264)]),.base (.forbidden [(1,22),(2,192),(3,264)])]
private theorem ok2376 : sourceBatch canon pool i pins db 2376 t2376=true := by decide +kernel
theorem src2384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2384 := sourceExtend h (src2376 h) ok2376
private def t2384 : Array Src := #[.base (.forbidden [(1,22),(3,192),(2,264)]),.base (.forbidden [(2,22),(1,192),(0,264)]),.base (.forbidden [(2,22),(1,192),(3,264)]),.base (.forbidden [(2,22),(3,192),(0,264)]),.base (.forbidden [(2,22),(3,192),(1,264)]),.base (.forbidden [(3,22),(1,192),(0,264)]),.base (.forbidden [(3,22),(2,192),(0,264)]),.base (.forbidden [(3,22),(2,192),(1,264)])]
private theorem ok2384 : sourceBatch canon pool i pins db 2384 t2384=true := by decide +kernel
theorem src2392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2392 := sourceExtend h (src2384 h) ok2384
private def t2392 : Array Src := #[.base (.forbidden [(0,22),(1,192),(3,288)]),.base (.forbidden [(0,22),(2,192),(1,288)]),.base (.forbidden [(0,22),(2,192),(3,288)]),.base (.forbidden [(0,22),(3,192),(1,288)]),.base (.forbidden [(0,22),(3,192),(2,288)]),.base (.forbidden [(1,22),(2,192),(0,288)]),.base (.forbidden [(1,22),(2,192),(3,288)]),.base (.forbidden [(1,22),(3,192),(0,288)])]
private theorem ok2392 : sourceBatch canon pool i pins db 2392 t2392=true := by decide +kernel
theorem src2400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2400 := sourceExtend h (src2392 h) ok2392
private def t2400 : Array Src := #[.base (.forbidden [(2,22),(1,192),(0,288)]),.base (.forbidden [(2,22),(1,192),(3,288)]),.base (.forbidden [(2,22),(3,192),(0,288)]),.base (.forbidden [(2,22),(3,192),(1,288)]),.base (.forbidden [(3,22),(1,192),(0,288)]),.base (.forbidden [(3,22),(2,192),(0,288)]),.base (.forbidden [(3,22),(2,192),(1,288)]),.base (.forbidden [(0,22),(1,192),(2,513)])]
private theorem ok2400 : sourceBatch canon pool i pins db 2400 t2400=true := by decide +kernel
theorem src2408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2408 := sourceExtend h (src2400 h) ok2400
private def t2408 : Array Src := #[.base (.forbidden [(0,22),(2,192),(1,513)]),.base (.forbidden [(0,22),(2,192),(3,513)]),.base (.forbidden [(0,22),(3,192),(1,513)]),.base (.forbidden [(0,22),(3,192),(2,513)]),.base (.forbidden [(1,22),(2,192),(0,513)]),.base (.forbidden [(1,22),(2,192),(3,513)]),.base (.forbidden [(1,22),(3,192),(0,513)]),.base (.forbidden [(1,22),(3,192),(2,513)])]
private theorem ok2408 : sourceBatch canon pool i pins db 2408 t2408=true := by decide +kernel
theorem src2416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2416 := sourceExtend h (src2408 h) ok2408
private def t2416 : Array Src := #[.base (.forbidden [(2,22),(1,192),(0,513)]),.base (.forbidden [(2,22),(3,192),(0,513)]),.base (.forbidden [(2,22),(3,192),(1,513)]),.base (.forbidden [(3,22),(1,192),(0,513)]),.base (.forbidden [(3,22),(1,192),(2,513)]),.base (.forbidden [(3,22),(2,192),(0,513)]),.base (.forbidden [(3,22),(2,192),(1,513)]),.base (.forbidden [(0,22),(1,192),(2,520)])]
private theorem ok2416 : sourceBatch canon pool i pins db 2416 t2416=true := by decide +kernel
theorem src2424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2424 := sourceExtend h (src2416 h) ok2416
private def t2424 : Array Src := #[.base (.forbidden [(0,22),(2,192),(1,520)]),.base (.forbidden [(0,22),(2,192),(3,520)]),.base (.forbidden [(0,22),(3,192),(1,520)]),.base (.forbidden [(0,22),(3,192),(2,520)]),.base (.forbidden [(1,22),(2,192),(0,520)]),.base (.forbidden [(1,22),(2,192),(3,520)]),.base (.forbidden [(1,22),(3,192),(0,520)]),.base (.forbidden [(1,22),(3,192),(2,520)])]
private theorem ok2424 : sourceBatch canon pool i pins db 2424 t2424=true := by decide +kernel
theorem src2432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2432 := sourceExtend h (src2424 h) ok2424
end FiveSorted
