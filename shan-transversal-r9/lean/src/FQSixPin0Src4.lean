import FQSixPin0Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin0
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.forbidden [(1,129),(2,48),(3,520)]),.base (.forbidden [(0,130),(1,260),(2,48)]),.base (.forbidden [(0,48),(2,516),(3,130)]),.base (.forbidden [(1,48),(2,516),(3,130)]),.base (.forbidden [(0,130),(2,516),(3,48)]),.base (.forbidden [(0,48),(1,132),(2,258)]),.base (.forbidden [(1,132),(2,48),(3,258)]),.base (.forbidden [(0,48),(1,514),(3,132)])]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.forbidden [(0,132),(1,514),(2,48)]),.base (.forbidden [(1,514),(2,48),(3,132)]),.base (.forbidden [(0,132),(1,514),(3,48)]),.base (.forbidden [(0,48),(1,136),(3,257)]),.base (.forbidden [(0,136),(2,48),(3,257)]),.base (.forbidden [(0,136),(2,257),(3,48)]),.base (.forbidden [(0,513),(1,136),(2,48)]),.base (.forbidden [(0,513),(2,136),(3,48)])]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.forbidden [(0,48),(1,257),(3,520)]),.base (.forbidden [(0,48),(2,257),(3,520)]),.base (.forbidden [(0,48),(2,516),(3,258)]),.base (.forbidden [(0,258),(1,48),(2,516)]),.base (.forbidden [(1,48),(2,516),(3,258)]),.base (.forbidden [(0,258),(2,516),(3,48)]),.base (.forbidden [(0,48),(1,514),(3,260)]),.base (.forbidden [(1,514),(2,48),(3,260)])]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.forbidden [(0,260),(1,514),(3,48)]),.base (.forbidden [(0,513),(1,48),(2,264)]),.base (.forbidden [(0,513),(1,264),(2,48)]),.base (.forbidden [(0,513),(1,264),(3,48)]),.base (.forbidden [(0,513),(2,264),(3,48)]),.base (.forbidden [(0,513),(1,48),(2,384)]),.base (.forbidden [(0,513),(1,48),(3,384)]),.base (.forbidden [(0,513),(1,384),(2,48)])]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.forbidden [(0,513),(2,48),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,48)]),.base (.forbidden [(0,513),(2,384),(3,48)]),.base (.forbidden [(0,48),(1,514),(2,384)]),.base (.forbidden [(0,48),(1,514),(3,384)]),.base (.forbidden [(0,384),(1,514),(2,48)]),.base (.forbidden [(0,384),(1,514),(3,48)]),.base (.forbidden [(0,48),(1,384),(2,516)])]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.forbidden [(0,384),(1,48),(2,516)]),.base (.forbidden [(0,70),(1,129),(3,520)]),.base (.forbidden [(0,136),(2,257),(3,70)]),.base (.forbidden [(0,513),(2,144),(3,70)]),.base (.forbidden [(0,70),(1,144),(3,520)]),.base (.forbidden [(0,70),(2,144),(3,520)]),.base (.forbidden [(0,70),(2,160),(3,520)]),.base (.forbidden [(0,70),(1,257),(3,520)])]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.forbidden [(0,70),(2,257),(3,520)]),.base (.forbidden [(0,513),(2,264),(3,70)]),.base (.forbidden [(0,513),(1,272),(3,70)]),.base (.forbidden [(0,70),(1,272),(3,520)]),.base (.forbidden [(0,513),(1,384),(3,70)]),.base (.forbidden [(0,70),(1,384),(3,520)]),.base (.forbidden [(1,73),(2,516),(3,144)]),.base (.forbidden [(1,514),(2,73),(3,160)])]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.forbidden [(1,73),(2,516),(3,160)]),.base (.forbidden [(1,73),(2,516),(3,258)]),.base (.forbidden [(1,514),(2,73),(3,260)]),.base (.forbidden [(1,73),(2,516),(3,288)]),.base (.forbidden [(1,514),(2,73),(3,384)]),.base (.forbidden [(1,73),(2,516),(3,384)]),.base (.forbidden [(0,80),(1,129),(3,260)]),.base (.forbidden [(0,80),(1,129),(2,516)])]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin0
