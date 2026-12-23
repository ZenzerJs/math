import FiveSortedSrc53

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3456 : Array Src := #[.base (.forbidden [(3,42),(0,129),(2,528)]),.base (.forbidden [(1,42),(0,129),(2,576)]),.base (.forbidden [(1,42),(0,129),(3,576)]),.base (.forbidden [(2,42),(0,129),(1,576)]),.base (.forbidden [(2,42),(0,129),(3,576)]),.base (.forbidden [(3,42),(0,129),(1,576)]),.base (.forbidden [(3,42),(0,129),(2,576)]),.base (.forbidden [(1,42),(0,129),(2,768)])]
private theorem ok3456 : sourceBatch canon pool i pins db 3456 t3456=true := by decide +kernel
theorem src3464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3464 := sourceExtend h (src3456 h) ok3456
private def t3464 : Array Src := #[.base (.forbidden [(1,42),(0,129),(3,768)]),.base (.forbidden [(2,42),(0,129),(1,768)]),.base (.forbidden [(2,42),(0,129),(3,768)]),.base (.forbidden [(3,42),(0,129),(1,768)]),.base (.forbidden [(3,42),(0,129),(2,768)]),.base (.forbidden [(3,42),(1,129),(0,768)]),.base (.forbidden [(0,42),(1,132),(3,257)]),.base (.forbidden [(0,42),(2,132),(3,257)])]
private theorem ok3464 : sourceBatch canon pool i pins db 3464 t3464=true := by decide +kernel
theorem src3472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3472 := sourceExtend h (src3464 h) ok3464
private def t3472 : Array Src := #[.base (.forbidden [(1,42),(0,132),(2,257)]),.base (.forbidden [(1,42),(0,132),(3,257)]),.base (.forbidden [(2,42),(0,132),(1,257)]),.base (.forbidden [(2,42),(0,132),(3,257)]),.base (.forbidden [(2,42),(1,132),(0,257)]),.base (.forbidden [(2,42),(1,132),(3,257)]),.base (.forbidden [(3,42),(0,132),(1,257)]),.base (.forbidden [(3,42),(0,132),(2,257)])]
private theorem ok3472 : sourceBatch canon pool i pins db 3472 t3472=true := by decide +kernel
theorem src3480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3480 := sourceExtend h (src3472 h) ok3472
private def t3480 : Array Src := #[.base (.forbidden [(3,42),(1,132),(0,257)]),.base (.forbidden [(3,42),(1,132),(2,257)]),.base (.forbidden [(0,42),(1,132),(2,272)]),.base (.forbidden [(0,42),(1,132),(3,272)]),.base (.forbidden [(0,42),(2,132),(1,272)]),.base (.forbidden [(1,42),(0,132),(2,272)]),.base (.forbidden [(1,42),(0,132),(3,272)]),.base (.forbidden [(2,42),(0,132),(1,272)])]
private theorem ok3480 : sourceBatch canon pool i pins db 3480 t3480=true := by decide +kernel
theorem src3488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3488 := sourceExtend h (src3480 h) ok3480
private def t3488 : Array Src := #[.base (.forbidden [(2,42),(0,132),(3,272)]),.base (.forbidden [(2,42),(1,132),(0,272)]),.base (.forbidden [(3,42),(0,132),(1,272)]),.base (.forbidden [(3,42),(0,132),(2,272)]),.base (.forbidden [(3,42),(1,132),(0,272)]),.base (.forbidden [(3,42),(1,132),(2,272)]),.base (.forbidden [(3,42),(2,132),(0,272)]),.base (.forbidden [(0,42),(1,132),(2,320)])]
private theorem ok3488 : sourceBatch canon pool i pins db 3488 t3488=true := by decide +kernel
theorem src3496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3496 := sourceExtend h (src3488 h) ok3488
private def t3496 : Array Src := #[.base (.forbidden [(0,42),(1,132),(3,320)]),.base (.forbidden [(0,42),(2,132),(3,320)]),.base (.forbidden [(1,42),(0,132),(3,320)]),.base (.forbidden [(2,42),(0,132),(1,320)]),.base (.forbidden [(2,42),(0,132),(3,320)]),.base (.forbidden [(2,42),(1,132),(0,320)]),.base (.forbidden [(2,42),(1,132),(3,320)]),.base (.forbidden [(3,42),(0,132),(1,320)])]
private theorem ok3496 : sourceBatch canon pool i pins db 3496 t3496=true := by decide +kernel
theorem src3504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3504 := sourceExtend h (src3496 h) ok3496
private def t3504 : Array Src := #[.base (.forbidden [(3,42),(0,132),(2,320)]),.base (.forbidden [(3,42),(1,132),(0,320)]),.base (.forbidden [(3,42),(1,132),(2,320)]),.base (.forbidden [(3,42),(2,132),(0,320)]),.base (.forbidden [(3,42),(2,132),(1,320)]),.base (.forbidden [(0,42),(1,132),(2,513)]),.base (.forbidden [(0,42),(1,132),(3,513)]),.base (.forbidden [(0,42),(2,132),(1,513)])]
private theorem ok3504 : sourceBatch canon pool i pins db 3504 t3504=true := by decide +kernel
theorem src3512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3512 := sourceExtend h (src3504 h) ok3504
private def t3512 : Array Src := #[.base (.forbidden [(0,42),(2,132),(3,513)]),.base (.forbidden [(1,42),(0,132),(2,513)]),.base (.forbidden [(1,42),(0,132),(3,513)]),.base (.forbidden [(2,42),(0,132),(1,513)]),.base (.forbidden [(2,42),(0,132),(3,513)]),.base (.forbidden [(2,42),(1,132),(0,513)]),.base (.forbidden [(2,42),(1,132),(3,513)]),.base (.forbidden [(3,42),(0,132),(2,513)])]
private theorem ok3512 : sourceBatch canon pool i pins db 3512 t3512=true := by decide +kernel
theorem src3520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3520 := sourceExtend h (src3512 h) ok3512
end FiveSorted
