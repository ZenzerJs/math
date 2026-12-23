import FiveSortedSrc58

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3776 : Array Src := #[.base (.forbidden [(1,42),(3,257),(0,516)]),.base (.forbidden [(2,42),(3,257),(0,516)]),.base (.forbidden [(2,42),(3,257),(1,516)]),.base (.forbidden [(3,42),(0,257),(2,516)]),.base (.forbidden [(3,42),(1,257),(0,516)]),.base (.forbidden [(0,42),(1,257),(2,528)]),.base (.forbidden [(0,42),(2,257),(3,528)]),.base (.forbidden [(0,42),(3,257),(1,528)])]
private theorem ok3776 : sourceBatch canon pool i pins db 3776 t3776=true := by decide +kernel
theorem src3784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3784 := sourceExtend h (src3776 h) ok3776
private def t3784 : Array Src := #[.base (.forbidden [(0,42),(3,257),(2,528)]),.base (.forbidden [(1,42),(3,257),(2,528)]),.base (.forbidden [(2,42),(1,257),(0,528)]),.base (.forbidden [(2,42),(1,257),(3,528)]),.base (.forbidden [(2,42),(3,257),(0,528)]),.base (.forbidden [(3,42),(0,257),(2,528)]),.base (.forbidden [(3,42),(1,257),(0,528)]),.base (.forbidden [(3,42),(2,257),(1,528)])]
private theorem ok3784 : sourceBatch canon pool i pins db 3784 t3784=true := by decide +kernel
theorem src3792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3792 := sourceExtend h (src3784 h) ok3784
private def t3792 : Array Src := #[.base (.forbidden [(0,42),(1,257),(2,576)]),.base (.forbidden [(0,42),(2,257),(1,576)]),.base (.forbidden [(0,42),(3,257),(1,576)]),.base (.forbidden [(0,42),(3,257),(2,576)]),.base (.forbidden [(1,42),(0,257),(2,576)]),.base (.forbidden [(1,42),(2,257),(3,576)]),.base (.forbidden [(2,42),(1,257),(0,576)]),.base (.forbidden [(2,42),(1,257),(3,576)])]
private theorem ok3792 : sourceBatch canon pool i pins db 3792 t3792=true := by decide +kernel
theorem src3800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3800 := sourceExtend h (src3792 h) ok3792
private def t3800 : Array Src := #[.base (.forbidden [(2,42),(3,257),(0,576)]),.base (.forbidden [(2,42),(3,257),(1,576)]),.base (.forbidden [(3,42),(0,257),(2,576)]),.base (.forbidden [(3,42),(1,257),(0,576)]),.base (.forbidden [(3,42),(1,257),(2,576)]),.base (.forbidden [(3,42),(2,257),(1,576)]),.base (.forbidden [(0,42),(1,257),(3,640)]),.base (.forbidden [(0,42),(2,257),(3,640)])]
private theorem ok3800 : sourceBatch canon pool i pins db 3800 t3800=true := by decide +kernel
theorem src3808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3808 := sourceExtend h (src3800 h) ok3800
private def t3808 : Array Src := #[.base (.forbidden [(1,42),(0,257),(3,640)]),.base (.forbidden [(1,42),(2,257),(3,640)]),.base (.forbidden [(2,42),(0,257),(3,640)]),.base (.forbidden [(2,42),(1,257),(3,640)]),.base (.forbidden [(0,42),(3,260),(2,513)]),.base (.forbidden [(2,42),(3,260),(1,513)]),.base (.forbidden [(3,42),(0,260),(1,513)]),.base (.forbidden [(3,42),(1,260),(2,513)])]
private theorem ok3808 : sourceBatch canon pool i pins db 3808 t3808=true := by decide +kernel
theorem src3816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3816 := sourceExtend h (src3808 h) ok3808
private def t3816 : Array Src := #[.base (.forbidden [(3,42),(2,260),(0,513)]),.base (.forbidden [(3,42),(2,260),(1,513)]),.base (.forbidden [(0,42),(1,260),(2,528)]),.base (.forbidden [(1,42),(0,260),(2,528)]),.base (.forbidden [(1,42),(2,260),(3,528)]),.base (.forbidden [(1,42),(3,260),(2,528)]),.base (.forbidden [(2,42),(0,260),(1,528)]),.base (.forbidden [(3,42),(0,260),(2,528)])]
private theorem ok3816 : sourceBatch canon pool i pins db 3816 t3816=true := by decide +kernel
theorem src3824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3824 := sourceExtend h (src3816 h) ok3816
private def t3824 : Array Src := #[.base (.forbidden [(3,42),(1,260),(2,528)]),.base (.forbidden [(3,42),(2,260),(1,528)]),.base (.forbidden [(0,42),(2,260),(3,576)]),.base (.forbidden [(0,42),(3,260),(1,576)]),.base (.forbidden [(0,42),(3,260),(2,576)]),.base (.forbidden [(1,42),(0,260),(2,576)]),.base (.forbidden [(1,42),(0,260),(3,576)]),.base (.forbidden [(1,42),(3,260),(0,576)])]
private theorem ok3824 : sourceBatch canon pool i pins db 3824 t3824=true := by decide +kernel
theorem src3832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3832 := sourceExtend h (src3824 h) ok3824
private def t3832 : Array Src := #[.base (.forbidden [(1,42),(3,260),(2,576)]),.base (.forbidden [(2,42),(0,260),(1,576)]),.base (.forbidden [(2,42),(1,260),(0,576)]),.base (.forbidden [(2,42),(1,260),(3,576)]),.base (.forbidden [(2,42),(3,260),(0,576)]),.base (.forbidden [(2,42),(3,260),(1,576)]),.base (.forbidden [(3,42),(0,260),(1,576)]),.base (.forbidden [(3,42),(0,260),(2,576)])]
private theorem ok3832 : sourceBatch canon pool i pins db 3832 t3832=true := by decide +kernel
theorem src3840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3840 := sourceExtend h (src3832 h) ok3832
end FiveSorted
