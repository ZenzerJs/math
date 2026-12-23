import FiveSortedSrc49

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t3200 : Array Src := #[.base (.forbidden [(2,36),(3,264),(1,528)]),.base (.forbidden [(3,36),(0,264),(1,528)]),.base (.forbidden [(3,36),(0,264),(2,528)]),.base (.forbidden [(3,36),(1,264),(0,528)]),.base (.forbidden [(3,36),(1,264),(2,528)]),.base (.forbidden [(3,36),(2,264),(0,528)]),.base (.forbidden [(3,36),(2,264),(1,528)]),.base (.forbidden [(0,36),(1,264),(3,640)])]
private theorem ok3200 : sourceBatch canon pool i pins db 3200 t3200=true := by decide +kernel
theorem src3208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3208 := sourceExtend h (src3200 h) ok3200
private def t3208 : Array Src := #[.base (.forbidden [(0,36),(2,264),(3,640)]),.base (.forbidden [(1,36),(0,264),(3,640)]),.base (.forbidden [(1,36),(2,264),(3,640)]),.base (.forbidden [(2,36),(0,264),(3,640)]),.base (.forbidden [(2,36),(1,264),(3,640)]),.base (.forbidden [(0,36),(1,272),(2,520)]),.base (.forbidden [(0,36),(1,272),(3,520)]),.base (.forbidden [(0,36),(2,272),(1,520)])]
private theorem ok3208 : sourceBatch canon pool i pins db 3208 t3208=true := by decide +kernel
theorem src3216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3216 := sourceExtend h (src3208 h) ok3208
private def t3216 : Array Src := #[.base (.forbidden [(0,36),(2,272),(3,520)]),.base (.forbidden [(0,36),(3,272),(1,520)]),.base (.forbidden [(0,36),(3,272),(2,520)]),.base (.forbidden [(1,36),(0,272),(2,520)]),.base (.forbidden [(1,36),(0,272),(3,520)]),.base (.forbidden [(1,36),(2,272),(0,520)]),.base (.forbidden [(1,36),(2,272),(3,520)]),.base (.forbidden [(1,36),(3,272),(0,520)])]
private theorem ok3216 : sourceBatch canon pool i pins db 3216 t3216=true := by decide +kernel
theorem src3224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3224 := sourceExtend h (src3216 h) ok3216
private def t3224 : Array Src := #[.base (.forbidden [(1,36),(3,272),(2,520)]),.base (.forbidden [(2,36),(0,272),(1,520)]),.base (.forbidden [(2,36),(0,272),(3,520)]),.base (.forbidden [(2,36),(1,272),(0,520)]),.base (.forbidden [(2,36),(1,272),(3,520)]),.base (.forbidden [(2,36),(3,272),(0,520)]),.base (.forbidden [(2,36),(3,272),(1,520)]),.base (.forbidden [(3,36),(0,272),(1,520)])]
private theorem ok3224 : sourceBatch canon pool i pins db 3224 t3224=true := by decide +kernel
theorem src3232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3232 := sourceExtend h (src3224 h) ok3224
private def t3232 : Array Src := #[.base (.forbidden [(3,36),(0,272),(2,520)]),.base (.forbidden [(3,36),(1,272),(0,520)]),.base (.forbidden [(3,36),(1,272),(2,520)]),.base (.forbidden [(3,36),(2,272),(0,520)]),.base (.forbidden [(3,36),(2,272),(1,520)]),.base (.forbidden [(0,36),(1,272),(3,640)]),.base (.forbidden [(0,36),(2,272),(3,640)]),.base (.forbidden [(1,36),(0,272),(3,640)])]
private theorem ok3232 : sourceBatch canon pool i pins db 3232 t3232=true := by decide +kernel
theorem src3240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3240 := sourceExtend h (src3232 h) ok3232
private def t3240 : Array Src := #[.base (.forbidden [(1,36),(2,272),(3,640)]),.base (.forbidden [(2,36),(0,272),(3,640)]),.base (.forbidden [(2,36),(1,272),(3,640)]),.base (.forbidden [(0,36),(2,384),(1,520)]),.base (.forbidden [(0,36),(3,384),(1,520)]),.base (.forbidden [(0,36),(3,384),(2,520)]),.base (.forbidden [(1,36),(2,384),(0,520)]),.base (.forbidden [(1,36),(3,384),(0,520)])]
private theorem ok3240 : sourceBatch canon pool i pins db 3240 t3240=true := by decide +kernel
theorem src3248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3248 := sourceExtend h (src3240 h) ok3240
private def t3248 : Array Src := #[.base (.forbidden [(1,36),(3,384),(2,520)]),.base (.forbidden [(2,36),(3,384),(0,520)]),.base (.forbidden [(2,36),(3,384),(1,520)]),.base (.forbidden [(3,36),(2,384),(0,520)]),.base (.forbidden [(3,36),(2,384),(1,520)]),.base (.forbidden [(0,36),(2,384),(1,528)]),.base (.forbidden [(0,36),(3,384),(1,528)]),.base (.forbidden [(0,36),(3,384),(2,528)])]
private theorem ok3248 : sourceBatch canon pool i pins db 3248 t3248=true := by decide +kernel
theorem src3256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3256 := sourceExtend h (src3248 h) ok3248
private def t3256 : Array Src := #[.base (.forbidden [(1,36),(2,384),(0,528)]),.base (.forbidden [(1,36),(3,384),(0,528)]),.base (.forbidden [(1,36),(3,384),(2,528)]),.base (.forbidden [(2,36),(3,384),(0,528)]),.base (.forbidden [(2,36),(3,384),(1,528)]),.base (.forbidden [(3,36),(2,384),(0,528)]),.base (.forbidden [(3,36),(2,384),(1,528)]),.base (.forbidden [(1,42),(2,68),(0,129)])]
private theorem ok3256 : sourceBatch canon pool i pins db 3256 t3256=true := by decide +kernel
theorem src3264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 3264 := sourceExtend h (src3256 h) ok3256
end FiveSorted
