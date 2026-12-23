import FiveSortedSrc51

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3328 : Array Src := #[.base (.forbidden [(2,42),(3,68),(0,528)]),.base (.forbidden [(2,42),(3,68),(1,528)]),.base (.forbidden [(3,42),(0,68),(1,528)]),.base (.forbidden [(3,42),(0,68),(2,528)]),.base (.forbidden [(3,42),(2,68),(0,528)]),.base (.forbidden [(3,42),(2,68),(1,528)]),.base (.forbidden [(0,42),(1,68),(3,640)]),.base (.forbidden [(0,42),(2,68),(3,640)])]
private theorem ok3328 : sourceBatch canon pool i pins db 3328 t3328=true := by decide +kernel
theorem src3336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3336 := sourceExtend h (src3328 h) ok3328
private def t3336 : Array Src := #[.base (.forbidden [(1,42),(0,68),(3,640)]),.base (.forbidden [(1,42),(2,68),(3,640)]),.base (.forbidden [(2,42),(0,68),(3,640)]),.base (.forbidden [(2,42),(1,68),(3,640)]),.base (.forbidden [(0,42),(1,68),(2,768)]),.base (.forbidden [(0,42),(2,68),(1,768)]),.base (.forbidden [(0,42),(3,68),(1,768)]),.base (.forbidden [(1,42),(0,68),(2,768)])]
private theorem ok3336 : sourceBatch canon pool i pins db 3336 t3336=true := by decide +kernel
theorem src3344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3344 := sourceExtend h (src3336 h) ok3336
private def t3344 : Array Src := #[.base (.forbidden [(1,42),(2,68),(0,768)]),.base (.forbidden [(1,42),(3,68),(0,768)]),.base (.forbidden [(2,42),(0,68),(1,768)]),.base (.forbidden [(2,42),(1,68),(0,768)]),.base (.forbidden [(2,42),(3,68),(0,768)]),.base (.forbidden [(2,42),(3,68),(1,768)]),.base (.forbidden [(3,42),(0,68),(1,768)]),.base (.forbidden [(3,42),(0,68),(2,768)])]
private theorem ok3344 : sourceBatch canon pool i pins db 3344 t3344=true := by decide +kernel
theorem src3352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3352 := sourceExtend h (src3344 h) ok3344
private def t3352 : Array Src := #[.base (.forbidden [(3,42),(1,68),(0,768)]),.base (.forbidden [(3,42),(2,68),(0,768)]),.base (.forbidden [(3,42),(2,68),(1,768)]),.base (.forbidden [(1,42),(2,80),(0,129)]),.base (.forbidden [(1,42),(3,80),(0,129)]),.base (.forbidden [(2,42),(1,80),(0,129)]),.base (.forbidden [(2,42),(3,80),(0,129)]),.base (.forbidden [(3,42),(1,80),(0,129)])]
private theorem ok3352 : sourceBatch canon pool i pins db 3352 t3352=true := by decide +kernel
theorem src3360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3360 := sourceExtend h (src3352 h) ok3352
private def t3360 : Array Src := #[.base (.forbidden [(3,42),(2,80),(0,129)]),.base (.forbidden [(0,42),(1,80),(2,132)]),.base (.forbidden [(0,42),(2,80),(1,132)]),.base (.forbidden [(0,42),(3,80),(1,132)]),.base (.forbidden [(0,42),(3,80),(2,132)]),.base (.forbidden [(2,42),(0,80),(1,132)]),.base (.forbidden [(2,42),(1,80),(0,132)]),.base (.forbidden [(2,42),(3,80),(0,132)])]
private theorem ok3360 : sourceBatch canon pool i pins db 3360 t3360=true := by decide +kernel
theorem src3368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3368 := sourceExtend h (src3360 h) ok3360
private def t3368 : Array Src := #[.base (.forbidden [(2,42),(3,80),(1,132)]),.base (.forbidden [(3,42),(0,80),(1,132)]),.base (.forbidden [(3,42),(0,80),(2,132)]),.base (.forbidden [(3,42),(1,80),(0,132)]),.base (.forbidden [(3,42),(2,80),(0,132)]),.base (.forbidden [(3,42),(2,80),(1,132)]),.base (.forbidden [(0,42),(3,80),(1,257)]),.base (.forbidden [(0,42),(3,80),(2,257)])]
private theorem ok3368 : sourceBatch canon pool i pins db 3368 t3368=true := by decide +kernel
theorem src3376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3376 := sourceExtend h (src3368 h) ok3368
private def t3376 : Array Src := #[.base (.forbidden [(1,42),(3,80),(2,257)]),.base (.forbidden [(2,42),(0,80),(1,257)]),.base (.forbidden [(3,42),(0,80),(1,257)]),.base (.forbidden [(3,42),(0,80),(2,257)]),.base (.forbidden [(3,42),(1,80),(0,257)]),.base (.forbidden [(1,42),(3,80),(0,260)]),.base (.forbidden [(2,42),(0,80),(1,260)]),.base (.forbidden [(2,42),(3,80),(0,260)])]
private theorem ok3376 : sourceBatch canon pool i pins db 3376 t3376=true := by decide +kernel
theorem src3384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3384 := sourceExtend h (src3376 h) ok3376
private def t3384 : Array Src := #[.base (.forbidden [(3,42),(0,80),(1,260)]),.base (.forbidden [(3,42),(1,80),(0,260)]),.base (.forbidden [(3,42),(1,80),(2,260)]),.base (.forbidden [(3,42),(2,80),(0,260)]),.base (.forbidden [(0,42),(1,80),(2,384)]),.base (.forbidden [(0,42),(1,80),(3,384)]),.base (.forbidden [(0,42),(2,80),(3,384)]),.base (.forbidden [(0,42),(3,80),(2,384)])]
private theorem ok3384 : sourceBatch canon pool i pins db 3384 t3384=true := by decide +kernel
theorem src3392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3392 := sourceExtend h (src3384 h) ok3384
end FiveSorted
