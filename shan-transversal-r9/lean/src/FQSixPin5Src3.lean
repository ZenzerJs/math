import FQSixPin5Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin5
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.forbidden [(1,136),(2,19),(3,576)]),.base (.forbidden [(0,160),(2,19),(3,576)]),.base (.forbidden [(1,160),(2,19),(3,576)]),.base (.forbidden [(0,260),(2,192),(3,19)]),.base (.forbidden [(0,260),(2,544),(3,19)]),.base (.forbidden [(1,260),(2,544),(3,19)]),.base (.forbidden [(0,260),(2,19),(3,576)]),.base (.forbidden [(1,260),(2,19),(3,576)])]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.forbidden [(0,264),(2,544),(3,19)]),.base (.forbidden [(1,264),(2,544),(3,19)]),.base (.forbidden [(1,264),(2,19),(3,576)]),.base (.forbidden [(0,384),(2,544),(3,19)]),.base (.forbidden [(1,384),(2,544),(3,19)]),.base (.forbidden [(0,384),(2,19),(3,576)]),.base (.forbidden [(1,384),(2,19),(3,576)]),.base (.forbidden [(0,28),(1,514),(2,129)])]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.forbidden [(1,514),(2,28),(3,129)]),.base (.forbidden [(1,514),(2,129),(3,28)]),.base (.forbidden [(0,28),(1,129),(2,544)]),.base (.forbidden [(1,28),(2,544),(3,129)]),.base (.forbidden [(1,129),(2,544),(3,28)]),.base (.forbidden [(0,513),(1,28),(2,130)]),.base (.forbidden [(0,513),(1,28),(3,130)]),.base (.forbidden [(0,513),(2,28),(3,130)])]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.forbidden [(0,513),(2,130),(3,28)]),.base (.forbidden [(0,28),(2,544),(3,130)]),.base (.forbidden [(0,130),(1,28),(2,544)]),.base (.forbidden [(0,28),(2,130),(3,576)]),.base (.forbidden [(0,513),(1,28),(3,160)]),.base (.forbidden [(0,513),(2,28),(3,160)]),.base (.forbidden [(0,28),(1,514),(3,160)]),.base (.forbidden [(0,513),(2,192),(3,28)])]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.forbidden [(0,28),(1,514),(3,257)]),.base (.forbidden [(1,28),(2,544),(3,257)]),.base (.forbidden [(0,513),(1,28),(3,258)]),.base (.forbidden [(0,513),(1,28),(3,384)]),.base (.forbidden [(0,513),(1,384),(2,28)]),.base (.forbidden [(0,513),(2,28),(3,384)]),.base (.forbidden [(0,513),(1,384),(3,28)]),.base (.forbidden [(0,513),(2,384),(3,28)])]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.forbidden [(0,28),(1,514),(3,384)]),.base (.forbidden [(0,384),(1,514),(2,28)]),.base (.forbidden [(0,384),(1,514),(3,28)]),.base (.forbidden [(0,28),(1,384),(2,544)]),.base (.forbidden [(0,384),(1,28),(2,544)]),.base (.forbidden [(0,130),(1,80),(3,37)]),.base (.forbidden [(0,80),(1,37),(3,258)]),.base (.forbidden [(0,130),(1,37),(3,576)])]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.forbidden [(1,514),(2,136),(3,37)]),.base (.forbidden [(1,37),(2,136),(3,576)]),.base (.forbidden [(1,37),(2,144),(3,576)]),.base (.forbidden [(1,514),(2,192),(3,37)]),.base (.forbidden [(0,264),(1,514),(3,37)]),.base (.forbidden [(0,264),(1,37),(3,576)]),.base (.forbidden [(1,514),(2,272),(3,37)]),.base (.forbidden [(1,37),(2,272),(3,576)])]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.forbidden [(0,384),(1,514),(3,37)]),.base (.forbidden [(0,384),(1,37),(3,576)]),.base (.forbidden [(1,37),(2,384),(3,576)]),.base (.forbidden [(0,42),(2,129),(3,576)]),.base (.forbidden [(0,513),(1,132),(3,42)]),.base (.forbidden [(0,513),(2,132),(3,42)]),.base (.forbidden [(0,42),(1,132),(3,576)]),.base (.forbidden [(0,42),(2,132),(3,576)])]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin5
