import FiveSortedSrc46

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3008 : Array Src := #[.base (.forbidden [(2,36),(1,67),(0,264)]),.base (.forbidden [(3,36),(1,67),(0,264)]),.base (.forbidden [(3,36),(1,67),(2,264)]),.base (.forbidden [(3,36),(2,67),(0,264)]),.base (.forbidden [(3,36),(2,67),(1,264)]),.base (.forbidden [(0,36),(1,67),(3,272)]),.base (.forbidden [(0,36),(2,67),(1,272)]),.base (.forbidden [(0,36),(3,67),(2,272)])]
private theorem ok3008 : sourceBatch canon pool i pins db 3008 t3008=true := by decide +kernel
theorem src3016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3016 := sourceExtend h (src3008 h) ok3008
private def t3016 : Array Src := #[.base (.forbidden [(1,36),(3,67),(0,272)]),.base (.forbidden [(1,36),(3,67),(2,272)]),.base (.forbidden [(2,36),(1,67),(3,272)]),.base (.forbidden [(3,36),(1,67),(0,272)]),.base (.forbidden [(3,36),(1,67),(2,272)]),.base (.forbidden [(3,36),(2,67),(0,272)]),.base (.forbidden [(3,36),(2,67),(1,272)]),.base (.forbidden [(0,36),(1,67),(2,384)])]
private theorem ok3016 : sourceBatch canon pool i pins db 3016 t3016=true := by decide +kernel
theorem src3024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3024 := sourceExtend h (src3016 h) ok3016
private def t3024 : Array Src := #[.base (.forbidden [(0,36),(1,67),(3,384)]),.base (.forbidden [(0,36),(2,67),(3,384)]),.base (.forbidden [(0,36),(3,67),(2,384)]),.base (.forbidden [(1,36),(0,67),(2,384)]),.base (.forbidden [(1,36),(0,67),(3,384)]),.base (.forbidden [(1,36),(2,67),(3,384)]),.base (.forbidden [(1,36),(3,67),(2,384)]),.base (.forbidden [(2,36),(0,67),(3,384)])]
private theorem ok3024 : sourceBatch canon pool i pins db 3024 t3024=true := by decide +kernel
theorem src3032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3032 := sourceExtend h (src3024 h) ok3024
private def t3032 : Array Src := #[.base (.forbidden [(2,36),(1,67),(3,384)]),.base (.forbidden [(3,36),(0,67),(2,384)]),.base (.forbidden [(3,36),(1,67),(2,384)]),.base (.forbidden [(0,36),(2,67),(1,520)]),.base (.forbidden [(1,36),(0,67),(2,520)]),.base (.forbidden [(1,36),(2,67),(0,520)]),.base (.forbidden [(1,36),(3,67),(0,520)]),.base (.forbidden [(1,36),(3,67),(2,520)])]
private theorem ok3032 : sourceBatch canon pool i pins db 3032 t3032=true := by decide +kernel
theorem src3040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3040 := sourceExtend h (src3032 h) ok3032
private def t3040 : Array Src := #[.base (.forbidden [(2,36),(3,67),(1,520)]),.base (.forbidden [(3,36),(1,67),(0,520)]),.base (.forbidden [(3,36),(1,67),(2,520)]),.base (.forbidden [(3,36),(2,67),(0,520)]),.base (.forbidden [(3,36),(2,67),(1,520)]),.base (.forbidden [(0,36),(1,67),(3,528)]),.base (.forbidden [(0,36),(2,67),(1,528)]),.base (.forbidden [(0,36),(3,67),(2,528)])]
private theorem ok3040 : sourceBatch canon pool i pins db 3040 t3040=true := by decide +kernel
theorem src3048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3048 := sourceExtend h (src3040 h) ok3040
private def t3048 : Array Src := #[.base (.forbidden [(1,36),(0,67),(2,528)]),.base (.forbidden [(1,36),(3,67),(0,528)]),.base (.forbidden [(1,36),(3,67),(2,528)]),.base (.forbidden [(2,36),(1,67),(3,528)]),.base (.forbidden [(3,36),(0,67),(2,528)]),.base (.forbidden [(3,36),(1,67),(0,528)]),.base (.forbidden [(3,36),(1,67),(2,528)]),.base (.forbidden [(3,36),(2,67),(1,528)])]
private theorem ok3048 : sourceBatch canon pool i pins db 3048 t3048=true := by decide +kernel
theorem src3056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3056 := sourceExtend h (src3048 h) ok3048
private def t3056 : Array Src := #[.base (.forbidden [(0,36),(1,67),(3,640)]),.base (.forbidden [(0,36),(2,67),(3,640)]),.base (.forbidden [(1,36),(0,67),(3,640)]),.base (.forbidden [(1,36),(2,67),(3,640)]),.base (.forbidden [(2,36),(0,67),(3,640)]),.base (.forbidden [(2,36),(1,67),(3,640)]),.base (.forbidden [(0,36),(2,67),(1,768)]),.base (.forbidden [(0,36),(2,67),(3,768)])]
private theorem ok3056 : sourceBatch canon pool i pins db 3056 t3056=true := by decide +kernel
theorem src3064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3064 := sourceExtend h (src3056 h) ok3056
private def t3064 : Array Src := #[.base (.forbidden [(0,36),(3,67),(1,768)]),.base (.forbidden [(0,36),(3,67),(2,768)]),.base (.forbidden [(1,36),(2,67),(0,768)]),.base (.forbidden [(1,36),(3,67),(0,768)]),.base (.forbidden [(2,36),(0,67),(1,768)]),.base (.forbidden [(2,36),(3,67),(0,768)]),.base (.forbidden [(2,36),(3,67),(1,768)]),.base (.forbidden [(3,36),(0,67),(1,768)])]
private theorem ok3064 : sourceBatch canon pool i pins db 3064 t3064=true := by decide +kernel
theorem src3072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3072 := sourceExtend h (src3064 h) ok3064
end FiveSorted
