import FiveSortedSrc111

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7168 : Array Src := #[.base (.forbidden [(0,132),(2,264),(1,576)]),.base (.forbidden [(0,132),(2,264),(3,576)]),.base (.forbidden [(0,132),(3,264),(1,576)]),.base (.forbidden [(0,132),(3,264),(2,576)]),.base (.forbidden [(1,132),(0,264),(2,576)]),.base (.forbidden [(1,132),(0,264),(3,576)]),.base (.forbidden [(1,132),(2,264),(0,576)]),.base (.forbidden [(1,132),(2,264),(3,576)])]
private theorem ok7168 : sourceBatch canon pool i pins db 7168 t7168=true := by decide +kernel
theorem src7176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7176 := sourceExtend h (src7168 h) ok7168
private def t7176 : Array Src := #[.base (.forbidden [(1,132),(3,264),(0,576)]),.base (.forbidden [(1,132),(3,264),(2,576)]),.base (.forbidden [(2,132),(0,264),(1,576)]),.base (.forbidden [(2,132),(0,264),(3,576)]),.base (.forbidden [(2,132),(1,264),(0,576)]),.base (.forbidden [(2,132),(1,264),(3,576)]),.base (.forbidden [(2,132),(3,264),(0,576)]),.base (.forbidden [(2,132),(3,264),(1,576)])]
private theorem ok7176 : sourceBatch canon pool i pins db 7176 t7176=true := by decide +kernel
theorem src7184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7184 := sourceExtend h (src7176 h) ok7176
private def t7184 : Array Src := #[.base (.forbidden [(3,132),(0,264),(2,576)]),.base (.forbidden [(3,132),(2,264),(0,576)]),.base (.forbidden [(0,132),(1,272),(2,513)]),.base (.forbidden [(0,132),(1,272),(3,513)]),.base (.forbidden [(0,132),(2,272),(1,513)]),.base (.forbidden [(0,132),(2,272),(3,513)]),.base (.forbidden [(0,132),(3,272),(1,513)]),.base (.forbidden [(0,132),(3,272),(2,513)])]
private theorem ok7184 : sourceBatch canon pool i pins db 7184 t7184=true := by decide +kernel
theorem src7192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7192 := sourceExtend h (src7184 h) ok7184
private def t7192 : Array Src := #[.base (.forbidden [(1,132),(0,272),(2,513)]),.base (.forbidden [(1,132),(0,272),(3,513)]),.base (.forbidden [(1,132),(2,272),(0,513)]),.base (.forbidden [(1,132),(2,272),(3,513)]),.base (.forbidden [(1,132),(3,272),(0,513)]),.base (.forbidden [(1,132),(3,272),(2,513)]),.base (.forbidden [(2,132),(0,272),(1,513)]),.base (.forbidden [(2,132),(0,272),(3,513)])]
private theorem ok7192 : sourceBatch canon pool i pins db 7192 t7192=true := by decide +kernel
theorem src7200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7200 := sourceExtend h (src7192 h) ok7192
private def t7200 : Array Src := #[.base (.forbidden [(2,132),(1,272),(3,513)]),.base (.forbidden [(2,132),(3,272),(1,513)]),.base (.forbidden [(0,132),(1,272),(2,520)]),.base (.forbidden [(0,132),(1,272),(3,520)]),.base (.forbidden [(0,132),(2,272),(1,520)]),.base (.forbidden [(0,132),(2,272),(3,520)]),.base (.forbidden [(0,132),(3,272),(1,520)]),.base (.forbidden [(0,132),(3,272),(2,520)])]
private theorem ok7200 : sourceBatch canon pool i pins db 7200 t7200=true := by decide +kernel
theorem src7208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7208 := sourceExtend h (src7200 h) ok7200
private def t7208 : Array Src := #[.base (.forbidden [(1,132),(0,272),(2,520)]),.base (.forbidden [(1,132),(0,272),(3,520)]),.base (.forbidden [(1,132),(2,272),(0,520)]),.base (.forbidden [(1,132),(2,272),(3,520)]),.base (.forbidden [(1,132),(3,272),(0,520)]),.base (.forbidden [(1,132),(3,272),(2,520)]),.base (.forbidden [(2,132),(0,272),(1,520)]),.base (.forbidden [(2,132),(0,272),(3,520)])]
private theorem ok7208 : sourceBatch canon pool i pins db 7208 t7208=true := by decide +kernel
theorem src7216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7216 := sourceExtend h (src7208 h) ok7208
private def t7216 : Array Src := #[.base (.forbidden [(2,132),(1,272),(0,520)]),.base (.forbidden [(2,132),(1,272),(3,520)]),.base (.forbidden [(2,132),(3,272),(0,520)]),.base (.forbidden [(2,132),(3,272),(1,520)]),.base (.forbidden [(3,132),(1,272),(0,520)]),.base (.forbidden [(0,132),(1,272),(2,544)]),.base (.forbidden [(0,132),(1,272),(3,544)]),.base (.forbidden [(0,132),(2,272),(1,544)])]
private theorem ok7216 : sourceBatch canon pool i pins db 7216 t7216=true := by decide +kernel
theorem src7224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7224 := sourceExtend h (src7216 h) ok7216
private def t7224 : Array Src := #[.base (.forbidden [(0,132),(2,272),(3,544)]),.base (.forbidden [(0,132),(3,272),(1,544)]),.base (.forbidden [(0,132),(3,272),(2,544)]),.base (.forbidden [(1,132),(0,272),(2,544)]),.base (.forbidden [(1,132),(0,272),(3,544)]),.base (.forbidden [(1,132),(2,272),(0,544)]),.base (.forbidden [(1,132),(2,272),(3,544)]),.base (.forbidden [(1,132),(3,272),(0,544)])]
private theorem ok7224 : sourceBatch canon pool i pins db 7224 t7224=true := by decide +kernel
theorem src7232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7232 := sourceExtend h (src7224 h) ok7224
end FiveSorted
