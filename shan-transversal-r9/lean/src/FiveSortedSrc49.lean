import FiveSortedSrc48

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3136 : Array Src := #[.base (.forbidden [(1,36),(2,144),(3,264)]),.base (.forbidden [(2,36),(0,144),(1,264)]),.base (.forbidden [(2,36),(0,144),(3,264)]),.base (.forbidden [(2,36),(1,144),(0,264)]),.base (.forbidden [(2,36),(1,144),(3,264)]),.base (.forbidden [(2,36),(3,144),(0,264)]),.base (.forbidden [(2,36),(3,144),(1,264)]),.base (.forbidden [(3,36),(0,144),(1,264)])]
private theorem ok3136 : sourceBatch canon pool i pins db 3136 t3136=true := by decide +kernel
theorem src3144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3144 := sourceExtend h (src3136 h) ok3136
private def t3144 : Array Src := #[.base (.forbidden [(3,36),(0,144),(2,264)]),.base (.forbidden [(3,36),(1,144),(0,264)]),.base (.forbidden [(3,36),(1,144),(2,264)]),.base (.forbidden [(3,36),(2,144),(0,264)]),.base (.forbidden [(3,36),(2,144),(1,264)]),.base (.forbidden [(0,36),(1,144),(2,520)]),.base (.forbidden [(0,36),(1,144),(3,520)]),.base (.forbidden [(0,36),(2,144),(1,520)])]
private theorem ok3144 : sourceBatch canon pool i pins db 3144 t3144=true := by decide +kernel
theorem src3152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3152 := sourceExtend h (src3144 h) ok3144
private def t3152 : Array Src := #[.base (.forbidden [(0,36),(2,144),(3,520)]),.base (.forbidden [(0,36),(3,144),(1,520)]),.base (.forbidden [(1,36),(0,144),(2,520)]),.base (.forbidden [(1,36),(2,144),(0,520)]),.base (.forbidden [(1,36),(2,144),(3,520)]),.base (.forbidden [(2,36),(0,144),(1,520)]),.base (.forbidden [(2,36),(0,144),(3,520)]),.base (.forbidden [(2,36),(1,144),(0,520)])]
private theorem ok3152 : sourceBatch canon pool i pins db 3152 t3152=true := by decide +kernel
theorem src3160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3160 := sourceExtend h (src3152 h) ok3152
private def t3160 : Array Src := #[.base (.forbidden [(2,36),(1,144),(3,520)]),.base (.forbidden [(2,36),(3,144),(1,520)]),.base (.forbidden [(3,36),(0,144),(2,520)]),.base (.forbidden [(3,36),(1,144),(0,520)]),.base (.forbidden [(3,36),(1,144),(2,520)]),.base (.forbidden [(3,36),(2,144),(0,520)]),.base (.forbidden [(3,36),(2,144),(1,520)]),.base (.forbidden [(0,36),(1,144),(2,768)])]
private theorem ok3160 : sourceBatch canon pool i pins db 3160 t3160=true := by decide +kernel
theorem src3168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3168 := sourceExtend h (src3160 h) ok3160
private def t3168 : Array Src := #[.base (.forbidden [(0,36),(1,144),(3,768)]),.base (.forbidden [(0,36),(2,144),(1,768)]),.base (.forbidden [(0,36),(2,144),(3,768)]),.base (.forbidden [(1,36),(2,144),(0,768)]),.base (.forbidden [(1,36),(2,144),(3,768)]),.base (.forbidden [(2,36),(0,144),(1,768)]),.base (.forbidden [(2,36),(1,144),(0,768)]),.base (.forbidden [(2,36),(1,144),(3,768)])]
private theorem ok3168 : sourceBatch canon pool i pins db 3168 t3168=true := by decide +kernel
theorem src3176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3176 := sourceExtend h (src3168 h) ok3168
private def t3176 : Array Src := #[.base (.forbidden [(2,36),(3,144),(0,768)]),.base (.forbidden [(2,36),(3,144),(1,768)]),.base (.forbidden [(3,36),(0,144),(1,768)]),.base (.forbidden [(3,36),(0,144),(2,768)]),.base (.forbidden [(3,36),(1,144),(0,768)]),.base (.forbidden [(3,36),(1,144),(2,768)]),.base (.forbidden [(3,36),(2,144),(0,768)]),.base (.forbidden [(3,36),(2,144),(1,768)])]
private theorem ok3176 : sourceBatch canon pool i pins db 3176 t3176=true := by decide +kernel
theorem src3184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3184 := sourceExtend h (src3176 h) ok3176
private def t3184 : Array Src := #[.base (.forbidden [(0,36),(1,264),(2,528)]),.base (.forbidden [(0,36),(1,264),(3,528)]),.base (.forbidden [(0,36),(2,264),(1,528)]),.base (.forbidden [(0,36),(2,264),(3,528)]),.base (.forbidden [(0,36),(3,264),(1,528)]),.base (.forbidden [(0,36),(3,264),(2,528)]),.base (.forbidden [(1,36),(0,264),(2,528)]),.base (.forbidden [(1,36),(0,264),(3,528)])]
private theorem ok3184 : sourceBatch canon pool i pins db 3184 t3184=true := by decide +kernel
theorem src3192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3192 := sourceExtend h (src3184 h) ok3184
private def t3192 : Array Src := #[.base (.forbidden [(1,36),(2,264),(0,528)]),.base (.forbidden [(1,36),(2,264),(3,528)]),.base (.forbidden [(1,36),(3,264),(0,528)]),.base (.forbidden [(1,36),(3,264),(2,528)]),.base (.forbidden [(2,36),(0,264),(1,528)]),.base (.forbidden [(2,36),(0,264),(3,528)]),.base (.forbidden [(2,36),(1,264),(3,528)]),.base (.forbidden [(2,36),(3,264),(0,528)])]
private theorem ok3192 : sourceBatch canon pool i pins db 3192 t3192=true := by decide +kernel
theorem src3200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3200 := sourceExtend h (src3192 h) ok3192
end FiveSorted
