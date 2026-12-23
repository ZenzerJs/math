import FiveSortedSrc54

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3520 : Array Src := #[.base (.forbidden [(3,42),(1,132),(0,513)]),.base (.forbidden [(3,42),(1,132),(2,513)]),.base (.forbidden [(0,42),(1,132),(2,528)]),.base (.forbidden [(0,42),(1,132),(3,528)]),.base (.forbidden [(0,42),(2,132),(1,528)]),.base (.forbidden [(0,42),(2,132),(3,528)]),.base (.forbidden [(1,42),(0,132),(2,528)]),.base (.forbidden [(1,42),(0,132),(3,528)])]
private theorem ok3520 : sourceBatch canon pool i pins db 3520 t3520=true := by decide +kernel
theorem src3528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3528 := sourceExtend h (src3520 h) ok3520
private def t3528 : Array Src := #[.base (.forbidden [(2,42),(0,132),(1,528)]),.base (.forbidden [(2,42),(1,132),(0,528)]),.base (.forbidden [(2,42),(1,132),(3,528)]),.base (.forbidden [(3,42),(0,132),(1,528)]),.base (.forbidden [(3,42),(0,132),(2,528)]),.base (.forbidden [(3,42),(1,132),(0,528)]),.base (.forbidden [(3,42),(1,132),(2,528)]),.base (.forbidden [(3,42),(2,132),(0,528)])]
private theorem ok3528 : sourceBatch canon pool i pins db 3528 t3528=true := by decide +kernel
theorem src3536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3536 := sourceExtend h (src3528 h) ok3528
private def t3536 : Array Src := #[.base (.forbidden [(0,42),(1,132),(2,576)]),.base (.forbidden [(0,42),(1,132),(3,576)]),.base (.forbidden [(0,42),(2,132),(1,576)]),.base (.forbidden [(0,42),(2,132),(3,576)]),.base (.forbidden [(1,42),(0,132),(2,576)]),.base (.forbidden [(1,42),(0,132),(3,576)]),.base (.forbidden [(1,42),(2,132),(0,576)]),.base (.forbidden [(2,42),(0,132),(1,576)])]
private theorem ok3536 : sourceBatch canon pool i pins db 3536 t3536=true := by decide +kernel
theorem src3544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3544 := sourceExtend h (src3536 h) ok3536
private def t3544 : Array Src := #[.base (.forbidden [(2,42),(0,132),(3,576)]),.base (.forbidden [(2,42),(1,132),(0,576)]),.base (.forbidden [(2,42),(1,132),(3,576)]),.base (.forbidden [(3,42),(0,132),(1,576)]),.base (.forbidden [(3,42),(0,132),(2,576)]),.base (.forbidden [(3,42),(1,132),(0,576)]),.base (.forbidden [(3,42),(1,132),(2,576)]),.base (.forbidden [(3,42),(2,132),(0,576)])]
private theorem ok3544 : sourceBatch canon pool i pins db 3544 t3544=true := by decide +kernel
theorem src3552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3552 := sourceExtend h (src3544 h) ok3544
private def t3552 : Array Src := #[.base (.forbidden [(3,42),(2,132),(1,576)]),.base (.forbidden [(0,42),(1,132),(2,768)]),.base (.forbidden [(0,42),(1,132),(3,768)]),.base (.forbidden [(0,42),(2,132),(1,768)]),.base (.forbidden [(0,42),(2,132),(3,768)]),.base (.forbidden [(1,42),(0,132),(2,768)]),.base (.forbidden [(1,42),(0,132),(3,768)]),.base (.forbidden [(1,42),(2,132),(0,768)])]
private theorem ok3552 : sourceBatch canon pool i pins db 3552 t3552=true := by decide +kernel
theorem src3560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3560 := sourceExtend h (src3552 h) ok3552
private def t3560 : Array Src := #[.base (.forbidden [(1,42),(2,132),(3,768)]),.base (.forbidden [(2,42),(0,132),(1,768)]),.base (.forbidden [(2,42),(0,132),(3,768)]),.base (.forbidden [(2,42),(1,132),(0,768)]),.base (.forbidden [(2,42),(1,132),(3,768)]),.base (.forbidden [(3,42),(0,132),(1,768)]),.base (.forbidden [(3,42),(0,132),(2,768)]),.base (.forbidden [(3,42),(1,132),(0,768)])]
private theorem ok3560 : sourceBatch canon pool i pins db 3560 t3560=true := by decide +kernel
theorem src3568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3568 := sourceExtend h (src3560 h) ok3560
private def t3568 : Array Src := #[.base (.forbidden [(3,42),(1,132),(2,768)]),.base (.forbidden [(3,42),(2,132),(0,768)]),.base (.forbidden [(3,42),(2,132),(1,768)]),.base (.forbidden [(0,42),(1,144),(2,257)]),.base (.forbidden [(0,42),(1,144),(3,257)]),.base (.forbidden [(0,42),(2,144),(1,257)]),.base (.forbidden [(0,42),(2,144),(3,257)]),.base (.forbidden [(1,42),(2,144),(0,257)])]
private theorem ok3568 : sourceBatch canon pool i pins db 3568 t3568=true := by decide +kernel
theorem src3576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3576 := sourceExtend h (src3568 h) ok3568
private def t3576 : Array Src := #[.base (.forbidden [(1,42),(2,144),(3,257)]),.base (.forbidden [(2,42),(0,144),(1,257)]),.base (.forbidden [(2,42),(0,144),(3,257)]),.base (.forbidden [(2,42),(1,144),(0,257)]),.base (.forbidden [(2,42),(1,144),(3,257)]),.base (.forbidden [(3,42),(1,144),(0,257)]),.base (.forbidden [(3,42),(1,144),(2,257)]),.base (.forbidden [(3,42),(2,144),(0,257)])]
private theorem ok3576 : sourceBatch canon pool i pins db 3576 t3576=true := by decide +kernel
theorem src3584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3584 := sourceExtend h (src3576 h) ok3576
end FiveSorted
