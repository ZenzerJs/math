import FQSixPin8Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin8
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.forbidden [(1,528),(2,129),(3,288)]),.base (.forbidden [(0,288),(1,528),(3,129)]),.base (.forbidden [(0,288),(1,129),(3,576)]),.base (.forbidden [(1,288),(2,129),(3,576)]),.base (.forbidden [(0,320),(1,528),(3,129)]),.base (.forbidden [(1,528),(2,320),(3,129)]),.base (.forbidden [(0,320),(1,129),(2,544)]),.base (.forbidden [(1,320),(2,544),(3,129)])]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.forbidden [(0,130),(1,257),(2,544)]),.base (.forbidden [(0,130),(2,544),(3,257)]),.base (.forbidden [(1,130),(2,544),(3,257)]),.base (.forbidden [(0,130),(2,257),(3,576)]),.base (.forbidden [(1,130),(2,257),(3,576)]),.base (.forbidden [(0,130),(1,528),(2,260)]),.base (.forbidden [(0,130),(1,528),(3,260)]),.base (.forbidden [(0,260),(1,528),(2,130)])]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.forbidden [(1,528),(2,130),(3,260)]),.base (.forbidden [(0,260),(1,528),(3,130)]),.base (.forbidden [(1,528),(2,260),(3,130)]),.base (.forbidden [(0,130),(1,260),(2,544)]),.base (.forbidden [(0,260),(1,130),(2,544)]),.base (.forbidden [(1,130),(2,544),(3,260)]),.base (.forbidden [(1,260),(2,544),(3,130)]),.base (.forbidden [(0,130),(1,528),(2,264)])]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.forbidden [(0,130),(1,528),(3,264)]),.base (.forbidden [(0,264),(1,528),(2,130)]),.base (.forbidden [(1,528),(2,130),(3,264)]),.base (.forbidden [(0,264),(1,528),(3,130)]),.base (.forbidden [(0,130),(1,264),(3,576)]),.base (.forbidden [(0,264),(1,130),(3,576)]),.base (.forbidden [(1,130),(2,264),(3,576)]),.base (.forbidden [(0,130),(2,544),(3,272)])]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.forbidden [(0,272),(1,130),(2,544)]),.base (.forbidden [(1,130),(2,544),(3,272)]),.base (.forbidden [(0,272),(2,544),(3,130)]),.base (.forbidden [(0,130),(2,272),(3,576)]),.base (.forbidden [(1,130),(2,272),(3,576)]),.base (.forbidden [(0,272),(2,130),(3,576)]),.base (.forbidden [(0,513),(1,130),(3,288)]),.base (.forbidden [(0,513),(1,288),(2,130)])]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.forbidden [(0,513),(2,130),(3,288)]),.base (.forbidden [(0,130),(1,528),(3,288)]),.base (.forbidden [(0,288),(1,528),(2,130)]),.base (.forbidden [(0,288),(1,528),(3,130)]),.base (.forbidden [(0,130),(1,288),(3,576)]),.base (.forbidden [(0,288),(1,130),(3,576)]),.base (.forbidden [(0,513),(1,130),(2,320)]),.base (.forbidden [(0,513),(1,320),(3,130)])]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.forbidden [(0,513),(2,320),(3,130)]),.base (.forbidden [(0,130),(1,528),(2,320)]),.base (.forbidden [(0,320),(1,528),(2,130)]),.base (.forbidden [(0,320),(1,528),(3,130)]),.base (.forbidden [(0,320),(1,130),(2,544)]),.base (.forbidden [(0,132),(1,528),(2,257)]),.base (.forbidden [(0,132),(1,528),(3,257)]),.base (.forbidden [(1,528),(2,132),(3,257)])]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.forbidden [(1,528),(2,257),(3,132)]),.base (.forbidden [(1,132),(2,257),(3,576)]),.base (.forbidden [(1,257),(2,132),(3,576)]),.base (.forbidden [(0,132),(1,528),(2,258)]),.base (.forbidden [(0,132),(1,528),(3,258)]),.base (.forbidden [(0,258),(1,528),(2,132)]),.base (.forbidden [(1,528),(2,132),(3,258)]),.base (.forbidden [(0,258),(1,528),(3,132)])]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin8
