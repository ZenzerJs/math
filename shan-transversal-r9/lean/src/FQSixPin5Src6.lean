import FQSixPin5Src5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t384 : Array Src := #[.base (.forbidden [(0,260),(1,129),(3,576)]),.base (.forbidden [(1,129),(2,260),(3,576)]),.base (.forbidden [(0,260),(2,129),(3,576)]),.base (.forbidden [(1,260),(2,129),(3,576)]),.base (.forbidden [(0,264),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,264)]),.base (.forbidden [(0,264),(2,544),(3,129)]),.base (.forbidden [(1,129),(2,544),(3,272)])]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 392 := sourceExtend h (src384 h) ok384
private def t392 : Array Src := #[.base (.forbidden [(0,272),(2,544),(3,129)]),.base (.forbidden [(1,272),(2,544),(3,129)]),.base (.forbidden [(1,129),(2,272),(3,576)]),.base (.forbidden [(0,272),(2,129),(3,576)]),.base (.forbidden [(1,272),(2,129),(3,576)]),.base (.forbidden [(0,288),(1,514),(2,129)]),.base (.forbidden [(1,514),(2,129),(3,288)]),.base (.forbidden [(0,288),(1,514),(3,129)])]
private theorem ok392 : sourceBatch canon pool i pins db 392 t392=true := by decide +kernel
theorem src400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 400 := sourceExtend h (src392 h) ok392
private def t400 : Array Src := #[.base (.forbidden [(1,288),(2,129),(3,576)]),.base (.forbidden [(0,320),(1,514),(2,129)]),.base (.forbidden [(0,320),(1,514),(3,129)]),.base (.forbidden [(1,514),(2,320),(3,129)]),.base (.forbidden [(1,320),(2,544),(3,129)]),.base (.forbidden [(0,130),(1,257),(2,544)]),.base (.forbidden [(1,257),(2,544),(3,130)]),.base (.forbidden [(1,257),(2,130),(3,576)])]
private theorem ok400 : sourceBatch canon pool i pins db 400 t400=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src400 h) ok400
private def t408 : Array Src := #[.base (.forbidden [(0,130),(1,260),(2,544)]),.base (.forbidden [(0,130),(2,544),(3,260)]),.base (.forbidden [(0,260),(2,544),(3,130)]),.base (.forbidden [(1,260),(2,544),(3,130)]),.base (.forbidden [(0,130),(1,264),(3,576)]),.base (.forbidden [(0,264),(2,130),(3,576)]),.base (.forbidden [(1,264),(2,130),(3,576)]),.base (.forbidden [(0,130),(2,544),(3,272)])]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 416 := sourceExtend h (src408 h) ok408
private def t416 : Array Src := #[.base (.forbidden [(0,272),(2,544),(3,130)]),.base (.forbidden [(1,272),(2,544),(3,130)]),.base (.forbidden [(0,130),(2,272),(3,576)]),.base (.forbidden [(0,272),(2,130),(3,576)]),.base (.forbidden [(1,272),(2,130),(3,576)]),.base (.forbidden [(0,513),(1,288),(2,130)]),.base (.forbidden [(0,513),(2,130),(3,288)]),.base (.forbidden [(0,513),(1,288),(3,130)])]
private theorem ok416 : sourceBatch canon pool i pins db 416 t416=true := by decide +kernel
theorem src424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 424 := sourceExtend h (src416 h) ok416
private def t424 : Array Src := #[.base (.forbidden [(0,130),(1,288),(3,576)]),.base (.forbidden [(0,513),(1,320),(2,130)]),.base (.forbidden [(0,513),(1,320),(3,130)]),.base (.forbidden [(0,132),(1,257),(3,576)]),.base (.forbidden [(0,132),(2,257),(3,576)]),.base (.forbidden [(1,257),(2,132),(3,576)]),.base (.forbidden [(0,132),(2,544),(3,258)]),.base (.forbidden [(1,132),(2,544),(3,258)])]
private theorem ok424 : sourceBatch canon pool i pins db 424 t424=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src424 h) ok424
private def t432 : Array Src := #[.base (.forbidden [(0,258),(2,544),(3,132)]),.base (.forbidden [(0,132),(1,264),(2,544)]),.base (.forbidden [(0,132),(2,544),(3,264)]),.base (.forbidden [(0,264),(1,132),(2,544)]),.base (.forbidden [(1,132),(2,544),(3,264)]),.base (.forbidden [(0,264),(2,544),(3,132)]),.base (.forbidden [(1,264),(2,544),(3,132)]),.base (.forbidden [(0,132),(2,264),(3,576)])]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 440 := sourceExtend h (src432 h) ok432
private def t440 : Array Src := #[.base (.forbidden [(1,132),(2,264),(3,576)]),.base (.forbidden [(1,264),(2,132),(3,576)]),.base (.forbidden [(0,513),(1,132),(2,272)]),.base (.forbidden [(0,513),(1,132),(3,272)]),.base (.forbidden [(0,513),(1,272),(2,132)]),.base (.forbidden [(0,513),(2,132),(3,272)]),.base (.forbidden [(0,513),(1,272),(3,132)]),.base (.forbidden [(0,513),(2,272),(3,132)])]
private theorem ok440 : sourceBatch canon pool i pins db 440 t440=true := by decide +kernel
theorem src448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 448 := sourceExtend h (src440 h) ok440
end FQSixPin5
