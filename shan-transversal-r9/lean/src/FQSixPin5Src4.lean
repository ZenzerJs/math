import FQSixPin5Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.forbidden [(0,513),(1,144),(3,42)]),.base (.forbidden [(0,513),(2,192),(3,42)]),.base (.forbidden [(0,42),(1,257),(3,576)]),.base (.forbidden [(0,513),(1,260),(3,42)]),.base (.forbidden [(0,42),(1,260),(3,576)]),.base (.forbidden [(0,513),(2,272),(3,42)]),.base (.forbidden [(0,42),(2,272),(3,576)]),.base (.forbidden [(0,513),(1,384),(3,42)])]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.forbidden [(0,42),(1,384),(3,576)]),.base (.forbidden [(0,70),(1,48),(2,129)]),.base (.forbidden [(0,384),(1,48),(2,70)]),.base (.forbidden [(0,264),(1,48),(2,129)]),.base (.forbidden [(0,264),(2,129),(3,48)]),.base (.forbidden [(0,48),(1,260),(2,130)]),.base (.forbidden [(0,260),(1,48),(2,130)]),.base (.forbidden [(1,260),(2,130),(3,48)])]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.forbidden [(0,48),(1,132),(2,258)]),.base (.forbidden [(1,48),(2,132),(3,258)]),.base (.forbidden [(0,48),(1,514),(2,132)]),.base (.forbidden [(0,48),(1,514),(3,132)]),.base (.forbidden [(0,132),(1,514),(3,48)]),.base (.forbidden [(1,514),(2,132),(3,48)]),.base (.forbidden [(0,48),(2,136),(3,257)]),.base (.forbidden [(0,513),(1,48),(2,136)])]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.forbidden [(0,513),(1,48),(3,136)]),.base (.forbidden [(0,513),(1,136),(3,48)]),.base (.forbidden [(0,513),(2,136),(3,48)]),.base (.forbidden [(0,48),(1,514),(2,260)]),.base (.forbidden [(0,48),(1,514),(3,260)]),.base (.forbidden [(0,260),(1,514),(3,48)]),.base (.forbidden [(1,514),(2,260),(3,48)]),.base (.forbidden [(0,513),(1,48),(2,264)])]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.forbidden [(0,513),(1,48),(3,264)]),.base (.forbidden [(0,513),(1,264),(3,48)]),.base (.forbidden [(0,513),(2,264),(3,48)]),.base (.forbidden [(0,513),(1,48),(2,384)]),.base (.forbidden [(0,513),(1,48),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,48)]),.base (.forbidden [(0,48),(1,514),(2,384)]),.base (.forbidden [(0,48),(1,514),(3,384)])]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.forbidden [(0,384),(1,514),(3,48)]),.base (.forbidden [(0,70),(1,264),(2,129)]),.base (.forbidden [(0,70),(2,129),(3,272)]),.base (.forbidden [(0,70),(2,544),(3,129)]),.base (.forbidden [(0,513),(1,136),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,136)]),.base (.forbidden [(0,70),(2,544),(3,136)]),.base (.forbidden [(0,513),(1,144),(2,70)])]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.forbidden [(0,513),(2,70),(3,144)]),.base (.forbidden [(0,70),(1,144),(2,544)]),.base (.forbidden [(0,70),(2,544),(3,144)]),.base (.forbidden [(0,513),(1,160),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,160)]),.base (.forbidden [(0,70),(1,257),(2,544)]),.base (.forbidden [(0,70),(2,544),(3,257)]),.base (.forbidden [(0,513),(1,264),(2,70)])]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.forbidden [(0,513),(2,70),(3,264)]),.base (.forbidden [(0,70),(1,264),(2,544)]),.base (.forbidden [(0,70),(2,544),(3,264)]),.base (.forbidden [(0,513),(2,70),(3,272)]),.base (.forbidden [(0,70),(2,544),(3,272)]),.base (.forbidden [(0,513),(1,384),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,384)]),.base (.forbidden [(0,70),(1,384),(2,544)])]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin5
