import FiveSortedSrc105

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6784 : Array Src := #[.base (.forbidden [(3,96),(2,384),(0,520)]),.base (.forbidden [(3,96),(2,384),(1,520)]),.base (.forbidden [(0,96),(2,384),(1,528)]),.base (.forbidden [(0,96),(2,384),(3,528)]),.base (.forbidden [(0,96),(3,384),(1,528)]),.base (.forbidden [(0,96),(3,384),(2,528)]),.base (.forbidden [(1,96),(0,384),(2,528)]),.base (.forbidden [(1,96),(2,384),(0,528)])]
private theorem ok6784 : sourceBatch canon pool i pins db 6784 t6784=true := by decide +kernel
theorem src6792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6792 := sourceExtend h (src6784 h) ok6784
private def t6792 : Array Src := #[.base (.forbidden [(1,96),(2,384),(3,528)]),.base (.forbidden [(1,96),(3,384),(0,528)]),.base (.forbidden [(1,96),(3,384),(2,528)]),.base (.forbidden [(2,96),(3,384),(0,528)]),.base (.forbidden [(2,96),(3,384),(1,528)]),.base (.forbidden [(3,96),(0,384),(2,528)]),.base (.forbidden [(3,96),(2,384),(0,528)]),.base (.forbidden [(3,96),(2,384),(1,528)])]
private theorem ok6792 : sourceBatch canon pool i pins db 6792 t6792=true := by decide +kernel
theorem src6800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6800 := sourceExtend h (src6792 h) ok6792
private def t6800 : Array Src := #[.base (.forbidden [(0,129),(1,260),(2,528)]),.base (.forbidden [(0,129),(1,260),(3,528)]),.base (.forbidden [(0,129),(2,260),(1,528)]),.base (.forbidden [(0,129),(2,260),(3,528)]),.base (.forbidden [(0,129),(3,260),(1,528)]),.base (.forbidden [(0,129),(3,260),(2,528)]),.base (.forbidden [(0,129),(1,260),(2,576)]),.base (.forbidden [(0,129),(1,260),(3,576)])]
private theorem ok6800 : sourceBatch canon pool i pins db 6800 t6800=true := by decide +kernel
theorem src6808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6808 := sourceExtend h (src6800 h) ok6800
private def t6808 : Array Src := #[.base (.forbidden [(0,129),(2,260),(1,576)]),.base (.forbidden [(0,129),(2,260),(3,576)]),.base (.forbidden [(0,129),(3,260),(1,576)]),.base (.forbidden [(0,129),(3,260),(2,576)]),.base (.forbidden [(1,129),(2,260),(3,576)]),.base (.forbidden [(0,129),(1,264),(2,544)]),.base (.forbidden [(0,129),(1,264),(3,544)]),.base (.forbidden [(0,129),(2,264),(1,544)])]
private theorem ok6808 : sourceBatch canon pool i pins db 6808 t6808=true := by decide +kernel
theorem src6816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6816 := sourceExtend h (src6808 h) ok6808
private def t6816 : Array Src := #[.base (.forbidden [(0,129),(2,264),(3,544)]),.base (.forbidden [(0,129),(3,264),(1,544)]),.base (.forbidden [(0,129),(3,264),(2,544)]),.base (.forbidden [(1,129),(3,264),(0,544)]),.base (.forbidden [(0,129),(1,264),(2,576)]),.base (.forbidden [(0,129),(1,264),(3,576)]),.base (.forbidden [(0,129),(2,264),(1,576)]),.base (.forbidden [(0,129),(2,264),(3,576)])]
private theorem ok6816 : sourceBatch canon pool i pins db 6816 t6816=true := by decide +kernel
theorem src6824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6824 := sourceExtend h (src6816 h) ok6816
private def t6824 : Array Src := #[.base (.forbidden [(0,129),(3,264),(1,576)]),.base (.forbidden [(0,129),(3,264),(2,576)]),.base (.forbidden [(1,129),(0,264),(2,576)]),.base (.forbidden [(0,129),(1,272),(2,516)]),.base (.forbidden [(0,129),(1,272),(3,516)]),.base (.forbidden [(0,129),(2,272),(1,516)]),.base (.forbidden [(0,129),(2,272),(3,516)]),.base (.forbidden [(0,129),(3,272),(1,516)])]
private theorem ok6824 : sourceBatch canon pool i pins db 6824 t6824=true := by decide +kernel
theorem src6832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6832 := sourceExtend h (src6824 h) ok6824
private def t6832 : Array Src := #[.base (.forbidden [(0,129),(3,272),(2,516)]),.base (.forbidden [(0,129),(1,272),(2,576)]),.base (.forbidden [(0,129),(1,272),(3,576)]),.base (.forbidden [(0,129),(2,272),(1,576)]),.base (.forbidden [(0,129),(2,272),(3,576)]),.base (.forbidden [(0,129),(3,272),(1,576)]),.base (.forbidden [(0,129),(3,272),(2,576)]),.base (.forbidden [(1,129),(2,272),(3,576)])]
private theorem ok6832 : sourceBatch canon pool i pins db 6832 t6832=true := by decide +kernel
theorem src6840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6840 := sourceExtend h (src6832 h) ok6832
private def t6840 : Array Src := #[.base (.forbidden [(2,129),(3,272),(0,576)]),.base (.forbidden [(0,129),(1,288),(2,520)]),.base (.forbidden [(0,129),(1,288),(3,520)]),.base (.forbidden [(0,129),(2,288),(1,520)]),.base (.forbidden [(0,129),(2,288),(3,520)]),.base (.forbidden [(0,129),(3,288),(1,520)]),.base (.forbidden [(0,129),(3,288),(2,520)]),.base (.forbidden [(0,129),(1,288),(2,576)])]
private theorem ok6840 : sourceBatch canon pool i pins db 6840 t6840=true := by decide +kernel
theorem src6848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6848 := sourceExtend h (src6840 h) ok6840
end FiveSorted
