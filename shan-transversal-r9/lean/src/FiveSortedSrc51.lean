import FiveSortedSrc50

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3264 : Array Src := #[.base (.forbidden [(1,42),(3,68),(0,129)]),.base (.forbidden [(2,42),(1,68),(0,129)]),.base (.forbidden [(2,42),(3,68),(0,129)]),.base (.forbidden [(3,42),(1,68),(0,129)]),.base (.forbidden [(3,42),(2,68),(0,129)]),.base (.forbidden [(0,42),(1,68),(2,144)]),.base (.forbidden [(0,42),(2,68),(1,144)]),.base (.forbidden [(0,42),(2,68),(3,144)])]
private theorem ok3264 : sourceBatch canon pool i pins db 3264 t3264=true := by decide +kernel
theorem src3272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3272 := sourceExtend h (src3264 h) ok3264
private def t3272 : Array Src := #[.base (.forbidden [(0,42),(3,68),(1,144)]),.base (.forbidden [(0,42),(3,68),(2,144)]),.base (.forbidden [(1,42),(0,68),(2,144)]),.base (.forbidden [(1,42),(3,68),(0,144)]),.base (.forbidden [(1,42),(3,68),(2,144)]),.base (.forbidden [(2,42),(0,68),(1,144)]),.base (.forbidden [(2,42),(1,68),(0,144)]),.base (.forbidden [(2,42),(3,68),(1,144)])]
private theorem ok3272 : sourceBatch canon pool i pins db 3272 t3272=true := by decide +kernel
theorem src3280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3280 := sourceExtend h (src3272 h) ok3272
private def t3280 : Array Src := #[.base (.forbidden [(3,42),(0,68),(1,144)]),.base (.forbidden [(3,42),(0,68),(2,144)]),.base (.forbidden [(3,42),(1,68),(2,144)]),.base (.forbidden [(3,42),(2,68),(1,144)]),.base (.forbidden [(0,42),(1,68),(3,257)]),.base (.forbidden [(0,42),(2,68),(1,257)]),.base (.forbidden [(0,42),(3,68),(2,257)]),.base (.forbidden [(1,42),(3,68),(2,257)])]
private theorem ok3280 : sourceBatch canon pool i pins db 3280 t3280=true := by decide +kernel
theorem src3288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3288 := sourceExtend h (src3280 h) ok3280
private def t3288 : Array Src := #[.base (.forbidden [(2,42),(1,68),(3,257)]),.base (.forbidden [(2,42),(3,68),(0,257)]),.base (.forbidden [(3,42),(0,68),(1,257)]),.base (.forbidden [(3,42),(2,68),(1,257)]),.base (.forbidden [(0,42),(2,68),(1,272)]),.base (.forbidden [(0,42),(3,68),(2,272)]),.base (.forbidden [(1,42),(3,68),(2,272)]),.base (.forbidden [(2,42),(3,68),(0,272)])]
private theorem ok3288 : sourceBatch canon pool i pins db 3288 t3288=true := by decide +kernel
theorem src3296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3296 := sourceExtend h (src3288 h) ok3288
private def t3296 : Array Src := #[.base (.forbidden [(2,42),(3,68),(1,272)]),.base (.forbidden [(3,42),(0,68),(2,272)]),.base (.forbidden [(3,42),(1,68),(0,272)]),.base (.forbidden [(3,42),(2,68),(0,272)]),.base (.forbidden [(3,42),(2,68),(1,272)]),.base (.forbidden [(0,42),(1,68),(2,384)]),.base (.forbidden [(0,42),(1,68),(3,384)]),.base (.forbidden [(0,42),(2,68),(3,384)])]
private theorem ok3296 : sourceBatch canon pool i pins db 3296 t3296=true := by decide +kernel
theorem src3304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3304 := sourceExtend h (src3296 h) ok3296
private def t3304 : Array Src := #[.base (.forbidden [(0,42),(3,68),(2,384)]),.base (.forbidden [(1,42),(0,68),(2,384)]),.base (.forbidden [(1,42),(0,68),(3,384)]),.base (.forbidden [(1,42),(2,68),(3,384)]),.base (.forbidden [(1,42),(3,68),(2,384)]),.base (.forbidden [(2,42),(0,68),(3,384)]),.base (.forbidden [(2,42),(1,68),(3,384)]),.base (.forbidden [(3,42),(0,68),(2,384)])]
private theorem ok3304 : sourceBatch canon pool i pins db 3304 t3304=true := by decide +kernel
theorem src3312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3312 := sourceExtend h (src3304 h) ok3304
private def t3312 : Array Src := #[.base (.forbidden [(3,42),(1,68),(2,384)]),.base (.forbidden [(0,42),(2,68),(1,513)]),.base (.forbidden [(0,42),(3,68),(1,513)]),.base (.forbidden [(1,42),(3,68),(0,513)]),.base (.forbidden [(1,42),(3,68),(2,513)]),.base (.forbidden [(2,42),(0,68),(1,513)]),.base (.forbidden [(2,42),(0,68),(3,513)]),.base (.forbidden [(2,42),(3,68),(0,513)])]
private theorem ok3312 : sourceBatch canon pool i pins db 3312 t3312=true := by decide +kernel
theorem src3320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3320 := sourceExtend h (src3312 h) ok3312
private def t3320 : Array Src := #[.base (.forbidden [(3,42),(0,68),(1,513)]),.base (.forbidden [(3,42),(0,68),(2,513)]),.base (.forbidden [(3,42),(1,68),(0,513)]),.base (.forbidden [(3,42),(2,68),(1,513)]),.base (.forbidden [(0,42),(3,68),(1,528)]),.base (.forbidden [(0,42),(3,68),(2,528)]),.base (.forbidden [(1,42),(3,68),(0,528)]),.base (.forbidden [(2,42),(1,68),(0,528)])]
private theorem ok3320 : sourceBatch canon pool i pins db 3320 t3320=true := by decide +kernel
theorem src3328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3328 := sourceExtend h (src3320 h) ok3320
end FiveSorted
