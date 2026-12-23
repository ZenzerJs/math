import FiveSortedSrc56

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3648 : Array Src := #[.base (.forbidden [(2,42),(0,144),(1,576)]),.base (.forbidden [(2,42),(0,144),(3,576)]),.base (.forbidden [(2,42),(1,144),(0,576)]),.base (.forbidden [(2,42),(1,144),(3,576)]),.base (.forbidden [(3,42),(0,144),(2,576)]),.base (.forbidden [(3,42),(1,144),(0,576)]),.base (.forbidden [(3,42),(1,144),(2,576)]),.base (.forbidden [(3,42),(2,144),(0,576)])]
private theorem ok3648 : sourceBatch canon pool i pins db 3648 t3648=true := by decide +kernel
theorem src3656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3656 := sourceExtend h (src3648 h) ok3648
private def t3656 : Array Src := #[.base (.forbidden [(3,42),(2,144),(1,576)]),.base (.forbidden [(0,42),(1,144),(2,768)]),.base (.forbidden [(0,42),(1,144),(3,768)]),.base (.forbidden [(0,42),(2,144),(1,768)]),.base (.forbidden [(0,42),(2,144),(3,768)]),.base (.forbidden [(0,42),(3,144),(1,768)]),.base (.forbidden [(1,42),(2,144),(0,768)]),.base (.forbidden [(1,42),(2,144),(3,768)])]
private theorem ok3656 : sourceBatch canon pool i pins db 3656 t3656=true := by decide +kernel
theorem src3664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3664 := sourceExtend h (src3656 h) ok3656
private def t3664 : Array Src := #[.base (.forbidden [(1,42),(3,144),(0,768)]),.base (.forbidden [(2,42),(0,144),(1,768)]),.base (.forbidden [(2,42),(1,144),(0,768)]),.base (.forbidden [(3,42),(0,144),(1,768)]),.base (.forbidden [(3,42),(0,144),(2,768)]),.base (.forbidden [(3,42),(1,144),(0,768)]),.base (.forbidden [(3,42),(1,144),(2,768)]),.base (.forbidden [(3,42),(2,144),(0,768)])]
private theorem ok3664 : sourceBatch canon pool i pins db 3664 t3664=true := by decide +kernel
theorem src3672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3672 := sourceExtend h (src3664 h) ok3664
private def t3672 : Array Src := #[.base (.forbidden [(3,42),(2,144),(1,768)]),.base (.forbidden [(0,42),(1,192),(3,257)]),.base (.forbidden [(0,42),(2,192),(1,257)]),.base (.forbidden [(0,42),(2,192),(3,257)]),.base (.forbidden [(0,42),(3,192),(1,257)]),.base (.forbidden [(0,42),(3,192),(2,257)]),.base (.forbidden [(1,42),(2,192),(0,257)]),.base (.forbidden [(1,42),(2,192),(3,257)])]
private theorem ok3672 : sourceBatch canon pool i pins db 3672 t3672=true := by decide +kernel
theorem src3680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3680 := sourceExtend h (src3672 h) ok3672
private def t3680 : Array Src := #[.base (.forbidden [(1,42),(3,192),(0,257)]),.base (.forbidden [(2,42),(1,192),(3,257)]),.base (.forbidden [(2,42),(3,192),(0,257)]),.base (.forbidden [(2,42),(3,192),(1,257)]),.base (.forbidden [(3,42),(1,192),(0,257)]),.base (.forbidden [(3,42),(2,192),(0,257)]),.base (.forbidden [(3,42),(2,192),(1,257)]),.base (.forbidden [(0,42),(1,192),(3,260)])]
private theorem ok3680 : sourceBatch canon pool i pins db 3680 t3680=true := by decide +kernel
theorem src3688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3688 := sourceExtend h (src3680 h) ok3680
private def t3688 : Array Src := #[.base (.forbidden [(0,42),(2,192),(1,260)]),.base (.forbidden [(0,42),(2,192),(3,260)]),.base (.forbidden [(0,42),(3,192),(1,260)]),.base (.forbidden [(0,42),(3,192),(2,260)]),.base (.forbidden [(1,42),(2,192),(0,260)]),.base (.forbidden [(1,42),(2,192),(3,260)]),.base (.forbidden [(1,42),(3,192),(0,260)]),.base (.forbidden [(1,42),(3,192),(2,260)])]
private theorem ok3688 : sourceBatch canon pool i pins db 3688 t3688=true := by decide +kernel
theorem src3696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3696 := sourceExtend h (src3688 h) ok3688
private def t3696 : Array Src := #[.base (.forbidden [(2,42),(1,192),(0,260)]),.base (.forbidden [(2,42),(1,192),(3,260)]),.base (.forbidden [(2,42),(3,192),(1,260)]),.base (.forbidden [(3,42),(1,192),(0,260)]),.base (.forbidden [(3,42),(2,192),(0,260)]),.base (.forbidden [(3,42),(2,192),(1,260)]),.base (.forbidden [(0,42),(1,192),(3,272)]),.base (.forbidden [(0,42),(2,192),(1,272)])]
private theorem ok3696 : sourceBatch canon pool i pins db 3696 t3696=true := by decide +kernel
theorem src3704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3704 := sourceExtend h (src3696 h) ok3696
private def t3704 : Array Src := #[.base (.forbidden [(0,42),(2,192),(3,272)]),.base (.forbidden [(0,42),(3,192),(1,272)]),.base (.forbidden [(0,42),(3,192),(2,272)]),.base (.forbidden [(1,42),(2,192),(0,272)]),.base (.forbidden [(1,42),(2,192),(3,272)]),.base (.forbidden [(1,42),(3,192),(0,272)]),.base (.forbidden [(2,42),(1,192),(0,272)]),.base (.forbidden [(2,42),(1,192),(3,272)])]
private theorem ok3704 : sourceBatch canon pool i pins db 3704 t3704=true := by decide +kernel
theorem src3712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3712 := sourceExtend h (src3704 h) ok3704
end FiveSorted
