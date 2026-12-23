import FQSixPin2Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin2
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.twoTriples 1 3 37 70),.base (.twoTriples 1 3 73 19),.base (.twoTriples 1 3 73 42),.base (.sameBlock 2 3 19),.base (.sameBlock 2 3 48),.base (.sameBlock 2 3 96),.base (.sameBlock 2 3 257),.base (.sameBlock 2 3 258)]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.sameBlock 2 3 264),.base (.sameBlock 2 3 272),.base (.twoTriples 2 3 19 37),.base (.twoTriples 2 3 42 19),.base (.twoTriples 2 3 42 37),.base (.twoTriples 2 3 42 70),.base (.twoTriples 2 3 73 19),.base (.forbidden [(0,132),(2,96),(3,19)])]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.forbidden [(1,132),(2,96),(3,19)]),.base (.forbidden [(0,288),(2,136),(3,19)]),.base (.forbidden [(1,320),(2,136),(3,19)]),.base (.forbidden [(0,136),(2,516),(3,19)]),.base (.forbidden [(0,160),(2,516),(3,19)]),.base (.forbidden [(0,192),(2,19),(3,260)]),.base (.forbidden [(0,192),(2,516),(3,19)]),.base (.forbidden [(1,192),(2,516),(3,19)])]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.forbidden [(0,288),(2,516),(3,19)]),.base (.forbidden [(1,288),(2,516),(3,19)]),.base (.forbidden [(0,320),(2,516),(3,19)]),.base (.forbidden [(1,320),(2,516),(3,19)]),.base (.forbidden [(0,320),(2,19),(3,640)]),.base (.forbidden [(1,320),(2,19),(3,640)]),.base (.forbidden [(0,384),(2,516),(3,19)]),.base (.forbidden [(0,513),(1,28),(2,96)])]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.forbidden [(0,513),(1,28),(3,96)]),.base (.forbidden [(0,28),(1,514),(2,96)]),.base (.forbidden [(0,28),(1,514),(3,96)]),.base (.forbidden [(0,28),(2,129),(3,258)]),.base (.forbidden [(0,28),(1,514),(2,129)]),.base (.forbidden [(1,514),(2,129),(3,28)]),.base (.forbidden [(0,130),(1,28),(3,257)]),.base (.forbidden [(0,513),(1,28),(2,130)])]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.forbidden [(0,513),(2,130),(3,28)]),.base (.forbidden [(0,513),(2,192),(3,28)]),.base (.forbidden [(0,28),(1,514),(3,257)]),.base (.forbidden [(0,513),(1,28),(2,258)]),.base (.forbidden [(0,513),(1,28),(3,258)]),.base (.forbidden [(0,513),(1,28),(2,288)]),.base (.forbidden [(0,513),(1,28),(3,288)]),.base (.forbidden [(0,513),(2,288),(3,28)])]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.forbidden [(0,28),(1,514),(2,288)]),.base (.forbidden [(0,28),(1,514),(3,288)]),.base (.forbidden [(0,288),(1,514),(3,28)]),.base (.forbidden [(0,288),(1,28),(3,640)]),.base (.forbidden [(0,513),(1,28),(2,320)]),.base (.forbidden [(0,513),(1,28),(3,320)]),.base (.forbidden [(0,513),(1,320),(3,28)]),.base (.forbidden [(0,513),(2,320),(3,28)])]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.forbidden [(0,28),(1,514),(2,320)]),.base (.forbidden [(0,28),(1,514),(3,320)]),.base (.forbidden [(0,28),(1,320),(3,640)]),.base (.forbidden [(0,513),(1,28),(2,384)]),.base (.forbidden [(0,513),(2,384),(3,28)]),.base (.forbidden [(0,28),(1,514),(2,384)]),.base (.forbidden [(0,384),(1,514),(3,28)]),.base (.forbidden [(0,80),(1,37),(2,130)])]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin2
