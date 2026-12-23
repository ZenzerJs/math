import FQSixPin6Src3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin6
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t256 : Array Src := #[.base (.forbidden [(0,513),(1,160),(2,28)]),.base (.forbidden [(0,513),(1,160),(3,28)]),.base (.forbidden [(0,160),(1,514),(2,28)]),.base (.forbidden [(0,28),(1,514),(3,257)]),.base (.forbidden [(1,514),(2,28),(3,257)]),.base (.forbidden [(0,28),(1,257),(2,544)]),.base (.forbidden [(1,28),(2,544),(3,257)]),.base (.forbidden [(1,257),(2,28),(3,640)])]
private theorem ok256 : sourceBatch canon pool i pins db 256 t256=true := by decide +kernel
theorem src264 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 264 := sourceExtend h (src256 h) ok256
private def t264 : Array Src := #[.base (.forbidden [(0,513),(1,28),(2,258)]),.base (.forbidden [(0,513),(1,28),(3,258)]),.base (.forbidden [(0,513),(2,28),(3,258)]),.base (.forbidden [(0,28),(2,544),(3,258)]),.base (.forbidden [(0,258),(1,28),(2,544)]),.base (.forbidden [(0,28),(2,258),(3,640)]),.base (.forbidden [(0,513),(1,288),(2,28)]),.base (.forbidden [(0,513),(2,28),(3,288)])]
private theorem ok264 : sourceBatch canon pool i pins db 264 t264=true := by decide +kernel
theorem src272 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 272 := sourceExtend h (src264 h) ok264
private def t272 : Array Src := #[.base (.forbidden [(0,28),(1,288),(3,640)]),.base (.forbidden [(0,288),(1,28),(3,640)]),.base (.forbidden [(0,513),(1,28),(2,320)]),.base (.forbidden [(0,513),(1,320),(2,28)]),.base (.forbidden [(0,513),(2,320),(3,28)]),.base (.forbidden [(0,28),(1,514),(2,320)]),.base (.forbidden [(0,320),(1,514),(2,28)]),.base (.forbidden [(0,320),(1,514),(3,28)])]
private theorem ok272 : sourceBatch canon pool i pins db 272 t272=true := by decide +kernel
theorem src280 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 280 := sourceExtend h (src272 h) ok272
private def t280 : Array Src := #[.base (.forbidden [(0,28),(1,320),(2,544)]),.base (.forbidden [(0,320),(1,28),(2,544)]),.base (.forbidden [(0,513),(1,28),(2,384)]),.base (.forbidden [(0,513),(1,384),(2,28)]),.base (.forbidden [(0,513),(1,384),(3,28)]),.base (.forbidden [(0,513),(2,384),(3,28)]),.base (.forbidden [(0,28),(1,514),(2,384)]),.base (.forbidden [(0,384),(1,514),(2,28)])]
private theorem ok280 : sourceBatch canon pool i pins db 280 t280=true := by decide +kernel
theorem src288 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 288 := sourceExtend h (src280 h) ok280
private def t288 : Array Src := #[.base (.forbidden [(0,384),(1,514),(3,28)]),.base (.forbidden [(0,28),(1,384),(2,544)]),.base (.forbidden [(0,384),(1,28),(2,544)]),.base (.forbidden [(0,80),(1,384),(3,37)]),.base (.forbidden [(0,80),(1,37),(3,640)]),.base (.forbidden [(0,130),(1,37),(3,264)]),.base (.forbidden [(0,136),(1,514),(3,37)]),.base (.forbidden [(0,264),(1,514),(3,37)])]
private theorem ok288 : sourceBatch canon pool i pins db 288 t288=true := by decide +kernel
theorem src296 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 296 := sourceExtend h (src288 h) ok288
private def t296 : Array Src := #[.base (.forbidden [(0,264),(1,37),(3,640)]),.base (.forbidden [(0,272),(1,514),(3,37)]),.base (.forbidden [(1,514),(2,272),(3,37)]),.base (.forbidden [(0,272),(1,37),(3,640)]),.base (.forbidden [(1,37),(2,272),(3,640)]),.base (.forbidden [(0,320),(1,37),(3,640)]),.base (.forbidden [(1,37),(2,320),(3,640)]),.base (.forbidden [(0,384),(1,514),(3,37)])]
private theorem ok296 : sourceBatch canon pool i pins db 296 t296=true := by decide +kernel
theorem src304 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 304 := sourceExtend h (src296 h) ok296
private def t304 : Array Src := #[.base (.forbidden [(1,514),(2,384),(3,37)]),.base (.forbidden [(0,42),(1,80),(3,640)]),.base (.forbidden [(0,513),(1,260),(3,42)]),.base (.forbidden [(0,42),(1,260),(3,640)]),.base (.forbidden [(0,42),(2,260),(3,640)]),.base (.forbidden [(0,513),(1,320),(3,42)]),.base (.forbidden [(0,513),(2,320),(3,42)]),.base (.forbidden [(0,42),(1,320),(3,640)])]
private theorem ok304 : sourceBatch canon pool i pins db 304 t304=true := by decide +kernel
theorem src312 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 312 := sourceExtend h (src304 h) ok304
private def t312 : Array Src := #[.base (.forbidden [(0,42),(2,320),(3,640)]),.base (.forbidden [(0,513),(1,384),(3,42)]),.base (.forbidden [(0,513),(2,384),(3,42)]),.base (.forbidden [(0,384),(1,48),(2,70)]),.base (.forbidden [(0,48),(2,70),(3,640)]),.base (.forbidden [(0,70),(1,48),(3,640)]),.base (.forbidden [(0,48),(2,73),(3,258)]),.base (.forbidden [(1,48),(2,73),(3,258)])]
private theorem ok312 : sourceBatch canon pool i pins db 312 t312=true := by decide +kernel
theorem src320 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 320 := sourceExtend h (src312 h) ok312
end FQSixPin6
