import FiveSortedSrc98

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6336 : Array Src := #[.base (.forbidden [(0,80),(3,258),(1,544)]),.base (.forbidden [(0,80),(3,258),(2,544)]),.base (.forbidden [(1,80),(0,258),(2,544)]),.base (.forbidden [(1,80),(0,258),(3,544)]),.base (.forbidden [(1,80),(2,258),(0,544)]),.base (.forbidden [(1,80),(2,258),(3,544)]),.base (.forbidden [(1,80),(3,258),(0,544)]),.base (.forbidden [(1,80),(3,258),(2,544)])]
private theorem ok6336 : sourceBatch canon pool i pins db 6336 t6336=true := by decide +kernel
theorem src6344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6344 := sourceExtend h (src6336 h) ok6336
private def t6344 : Array Src := #[.base (.forbidden [(2,80),(0,258),(1,544)]),.base (.forbidden [(2,80),(0,258),(3,544)]),.base (.forbidden [(2,80),(1,258),(3,544)]),.base (.forbidden [(2,80),(3,258),(0,544)]),.base (.forbidden [(2,80),(3,258),(1,544)]),.base (.forbidden [(3,80),(0,258),(1,544)]),.base (.forbidden [(3,80),(0,258),(2,544)]),.base (.forbidden [(3,80),(1,258),(0,544)])]
private theorem ok6344 : sourceBatch canon pool i pins db 6344 t6344=true := by decide +kernel
theorem src6352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6352 := sourceExtend h (src6344 h) ok6344
private def t6352 : Array Src := #[.base (.forbidden [(3,80),(1,258),(2,544)]),.base (.forbidden [(3,80),(2,258),(0,544)]),.base (.forbidden [(3,80),(2,258),(1,544)]),.base (.forbidden [(0,80),(1,258),(3,640)]),.base (.forbidden [(0,80),(2,258),(3,640)]),.base (.forbidden [(1,80),(0,258),(3,640)]),.base (.forbidden [(1,80),(2,258),(3,640)]),.base (.forbidden [(2,80),(0,258),(3,640)])]
private theorem ok6352 : sourceBatch canon pool i pins db 6352 t6352=true := by decide +kernel
theorem src6360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6360 := sourceExtend h (src6352 h) ok6352
private def t6360 : Array Src := #[.base (.forbidden [(2,80),(1,258),(3,640)]),.base (.forbidden [(0,80),(1,260),(2,513)]),.base (.forbidden [(0,80),(1,260),(3,513)]),.base (.forbidden [(0,80),(2,260),(1,513)]),.base (.forbidden [(0,80),(2,260),(3,513)]),.base (.forbidden [(0,80),(3,260),(1,513)]),.base (.forbidden [(0,80),(3,260),(2,513)]),.base (.forbidden [(1,80),(0,260),(2,513)])]
private theorem ok6360 : sourceBatch canon pool i pins db 6360 t6360=true := by decide +kernel
theorem src6368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6368 := sourceExtend h (src6360 h) ok6360
private def t6368 : Array Src := #[.base (.forbidden [(1,80),(0,260),(3,513)]),.base (.forbidden [(1,80),(2,260),(0,513)]),.base (.forbidden [(1,80),(2,260),(3,513)]),.base (.forbidden [(1,80),(3,260),(0,513)]),.base (.forbidden [(1,80),(3,260),(2,513)]),.base (.forbidden [(2,80),(0,260),(1,513)]),.base (.forbidden [(2,80),(0,260),(3,513)]),.base (.forbidden [(2,80),(1,260),(3,513)])]
private theorem ok6368 : sourceBatch canon pool i pins db 6368 t6368=true := by decide +kernel
theorem src6376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6376 := sourceExtend h (src6368 h) ok6368
private def t6376 : Array Src := #[.base (.forbidden [(2,80),(3,260),(0,513)]),.base (.forbidden [(2,80),(3,260),(1,513)]),.base (.forbidden [(3,80),(0,260),(1,513)]),.base (.forbidden [(3,80),(0,260),(2,513)]),.base (.forbidden [(3,80),(1,260),(0,513)]),.base (.forbidden [(3,80),(1,260),(2,513)]),.base (.forbidden [(3,80),(2,260),(0,513)]),.base (.forbidden [(3,80),(2,260),(1,513)])]
private theorem ok6376 : sourceBatch canon pool i pins db 6376 t6376=true := by decide +kernel
theorem src6384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6384 := sourceExtend h (src6376 h) ok6376
private def t6384 : Array Src := #[.base (.forbidden [(0,80),(1,260),(3,640)]),.base (.forbidden [(0,80),(2,260),(3,640)]),.base (.forbidden [(1,80),(0,260),(3,640)]),.base (.forbidden [(1,80),(2,260),(3,640)]),.base (.forbidden [(2,80),(0,260),(3,640)]),.base (.forbidden [(2,80),(1,260),(3,640)]),.base (.forbidden [(0,80),(1,288),(2,514)]),.base (.forbidden [(0,80),(1,288),(3,514)])]
private theorem ok6384 : sourceBatch canon pool i pins db 6384 t6384=true := by decide +kernel
theorem src6392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6392 := sourceExtend h (src6384 h) ok6384
private def t6392 : Array Src := #[.base (.forbidden [(0,80),(2,288),(1,514)]),.base (.forbidden [(0,80),(2,288),(3,514)]),.base (.forbidden [(0,80),(3,288),(1,514)]),.base (.forbidden [(0,80),(3,288),(2,514)]),.base (.forbidden [(1,80),(0,288),(2,514)]),.base (.forbidden [(1,80),(0,288),(3,514)]),.base (.forbidden [(1,80),(2,288),(0,514)]),.base (.forbidden [(1,80),(2,288),(3,514)])]
private theorem ok6392 : sourceBatch canon pool i pins db 6392 t6392=true := by decide +kernel
theorem src6400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6400 := sourceExtend h (src6392 h) ok6392
end FiveSorted
