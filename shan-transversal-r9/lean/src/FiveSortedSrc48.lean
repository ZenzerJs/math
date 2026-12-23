import FiveSortedSrc47

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3072 : Array Src := #[.base (.forbidden [(3,36),(1,67),(0,768)]),.base (.forbidden [(3,36),(1,67),(2,768)]),.base (.forbidden [(3,36),(2,67),(0,768)]),.base (.forbidden [(3,36),(2,67),(1,768)]),.base (.forbidden [(0,36),(1,136),(2,272)]),.base (.forbidden [(0,36),(1,136),(3,272)]),.base (.forbidden [(0,36),(2,136),(1,272)]),.base (.forbidden [(0,36),(2,136),(3,272)])]
private theorem ok3072 : sourceBatch canon pool i pins db 3072 t3072=true := by decide +kernel
theorem src3080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3080 := sourceExtend h (src3072 h) ok3072
private def t3080 : Array Src := #[.base (.forbidden [(1,36),(0,136),(2,272)]),.base (.forbidden [(1,36),(0,136),(3,272)]),.base (.forbidden [(1,36),(2,136),(0,272)]),.base (.forbidden [(2,36),(0,136),(1,272)]),.base (.forbidden [(2,36),(0,136),(3,272)]),.base (.forbidden [(2,36),(1,136),(0,272)]),.base (.forbidden [(2,36),(1,136),(3,272)]),.base (.forbidden [(3,36),(0,136),(1,272)])]
private theorem ok3080 : sourceBatch canon pool i pins db 3080 t3080=true := by decide +kernel
theorem src3088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3088 := sourceExtend h (src3080 h) ok3080
private def t3088 : Array Src := #[.base (.forbidden [(3,36),(0,136),(2,272)]),.base (.forbidden [(3,36),(1,136),(0,272)]),.base (.forbidden [(3,36),(1,136),(2,272)]),.base (.forbidden [(3,36),(2,136),(0,272)]),.base (.forbidden [(3,36),(2,136),(1,272)]),.base (.forbidden [(0,36),(1,136),(2,528)]),.base (.forbidden [(0,36),(1,136),(3,528)]),.base (.forbidden [(0,36),(2,136),(1,528)])]
private theorem ok3088 : sourceBatch canon pool i pins db 3088 t3088=true := by decide +kernel
theorem src3096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3096 := sourceExtend h (src3088 h) ok3088
private def t3096 : Array Src := #[.base (.forbidden [(0,36),(2,136),(3,528)]),.base (.forbidden [(1,36),(0,136),(2,528)]),.base (.forbidden [(1,36),(0,136),(3,528)]),.base (.forbidden [(1,36),(2,136),(0,528)]),.base (.forbidden [(1,36),(2,136),(3,528)]),.base (.forbidden [(2,36),(0,136),(1,528)]),.base (.forbidden [(2,36),(0,136),(3,528)]),.base (.forbidden [(2,36),(1,136),(0,528)])]
private theorem ok3096 : sourceBatch canon pool i pins db 3096 t3096=true := by decide +kernel
theorem src3104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3104 := sourceExtend h (src3096 h) ok3096
private def t3104 : Array Src := #[.base (.forbidden [(2,36),(1,136),(3,528)]),.base (.forbidden [(3,36),(0,136),(1,528)]),.base (.forbidden [(3,36),(0,136),(2,528)]),.base (.forbidden [(3,36),(1,136),(0,528)]),.base (.forbidden [(3,36),(1,136),(2,528)]),.base (.forbidden [(3,36),(2,136),(0,528)]),.base (.forbidden [(3,36),(2,136),(1,528)]),.base (.forbidden [(0,36),(1,136),(2,768)])]
private theorem ok3104 : sourceBatch canon pool i pins db 3104 t3104=true := by decide +kernel
theorem src3112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3112 := sourceExtend h (src3104 h) ok3104
private def t3112 : Array Src := #[.base (.forbidden [(0,36),(1,136),(3,768)]),.base (.forbidden [(0,36),(2,136),(1,768)]),.base (.forbidden [(0,36),(2,136),(3,768)]),.base (.forbidden [(1,36),(0,136),(2,768)]),.base (.forbidden [(1,36),(0,136),(3,768)]),.base (.forbidden [(1,36),(2,136),(0,768)]),.base (.forbidden [(1,36),(2,136),(3,768)]),.base (.forbidden [(2,36),(0,136),(1,768)])]
private theorem ok3112 : sourceBatch canon pool i pins db 3112 t3112=true := by decide +kernel
theorem src3120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3120 := sourceExtend h (src3112 h) ok3112
private def t3120 : Array Src := #[.base (.forbidden [(2,36),(0,136),(3,768)]),.base (.forbidden [(2,36),(1,136),(0,768)]),.base (.forbidden [(2,36),(1,136),(3,768)]),.base (.forbidden [(3,36),(0,136),(1,768)]),.base (.forbidden [(3,36),(0,136),(2,768)]),.base (.forbidden [(3,36),(1,136),(0,768)]),.base (.forbidden [(3,36),(1,136),(2,768)]),.base (.forbidden [(3,36),(2,136),(0,768)])]
private theorem ok3120 : sourceBatch canon pool i pins db 3120 t3120=true := by decide +kernel
theorem src3128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3128 := sourceExtend h (src3120 h) ok3120
private def t3128 : Array Src := #[.base (.forbidden [(3,36),(2,136),(1,768)]),.base (.forbidden [(0,36),(1,144),(2,264)]),.base (.forbidden [(0,36),(1,144),(3,264)]),.base (.forbidden [(0,36),(2,144),(1,264)]),.base (.forbidden [(0,36),(2,144),(3,264)]),.base (.forbidden [(0,36),(3,144),(1,264)]),.base (.forbidden [(1,36),(0,144),(3,264)]),.base (.forbidden [(1,36),(2,144),(0,264)])]
private theorem ok3128 : sourceBatch canon pool i pins db 3128 t3128=true := by decide +kernel
theorem src3136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3136 := sourceExtend h (src3128 h) ok3128
end FiveSorted
