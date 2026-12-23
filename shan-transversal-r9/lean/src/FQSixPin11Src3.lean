import FQSixPin11Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin11
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.sameBlock 2 3 288),.base (.twoTriples 2 3 19 42),.base (.twoTriples 2 3 28 19),.base (.twoTriples 2 3 28 42),.base (.twoTriples 2 3 37 42),.base (.forbidden [(0,132),(1,544),(2,19)]),.base (.forbidden [(0,132),(1,544),(3,19)]),.base (.forbidden [(0,132),(1,19),(2,576)])]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.forbidden [(1,132),(2,576),(3,19)]),.base (.forbidden [(0,136),(1,544),(2,19)]),.base (.forbidden [(0,136),(1,19),(2,576)]),.base (.forbidden [(0,160),(1,19),(2,576)]),.base (.forbidden [(0,160),(2,576),(3,19)]),.base (.forbidden [(1,192),(2,19),(3,288)]),.base (.forbidden [(0,192),(1,544),(2,19)]),.base (.forbidden [(0,192),(1,544),(3,19)])]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.forbidden [(0,260),(1,544),(2,19)]),.base (.forbidden [(0,260),(1,544),(3,19)]),.base (.forbidden [(1,544),(2,260),(3,19)]),.base (.forbidden [(0,260),(1,19),(2,576)]),.base (.forbidden [(1,19),(2,260),(3,640)]),.base (.forbidden [(0,264),(1,544),(2,19)]),.base (.forbidden [(0,264),(1,19),(2,576)]),.base (.forbidden [(1,19),(2,264),(3,640)])]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.forbidden [(1,19),(2,576),(3,288)]),.base (.forbidden [(1,544),(2,19),(3,320)]),.base (.forbidden [(1,320),(2,19),(3,640)]),.base (.forbidden [(0,384),(1,544),(2,19)]),.base (.forbidden [(0,384),(1,544),(3,19)]),.base (.forbidden [(1,544),(2,384),(3,19)]),.base (.forbidden [(1,384),(2,576),(3,19)]),.base (.forbidden [(0,160),(1,28),(2,576)])]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.forbidden [(0,192),(2,28),(3,288)]),.base (.forbidden [(1,192),(2,28),(3,288)]),.base (.forbidden [(0,192),(1,544),(2,28)]),.base (.forbidden [(0,257),(1,544),(3,28)]),.base (.forbidden [(1,544),(2,257),(3,28)]),.base (.forbidden [(0,257),(1,28),(2,576)]),.base (.forbidden [(1,257),(2,576),(3,28)]),.base (.forbidden [(1,28),(2,257),(3,640)])]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.forbidden [(0,258),(1,544),(2,28)]),.base (.forbidden [(0,258),(1,544),(3,28)]),.base (.forbidden [(1,28),(2,576),(3,288)]),.base (.forbidden [(1,28),(2,288),(3,640)]),.base (.forbidden [(1,544),(2,28),(3,320)]),.base (.forbidden [(1,544),(2,384),(3,28)]),.base (.forbidden [(1,384),(2,576),(3,28)]),.base (.forbidden [(0,37),(1,144),(2,576)])]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.forbidden [(1,144),(2,576),(3,37)]),.base (.forbidden [(0,192),(2,37),(3,272)]),.base (.forbidden [(0,528),(1,192),(2,37)]),.base (.forbidden [(0,528),(1,192),(3,37)]),.base (.forbidden [(0,37),(1,258),(2,576)]),.base (.forbidden [(0,37),(2,258),(3,640)]),.base (.forbidden [(0,37),(1,264),(2,576)]),.base (.forbidden [(0,37),(2,264),(3,640)])]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.forbidden [(0,37),(2,576),(3,272)]),.base (.forbidden [(0,528),(2,37),(3,320)]),.base (.forbidden [(0,528),(1,320),(3,37)]),.base (.forbidden [(0,528),(1,384),(2,37)]),.base (.forbidden [(0,528),(1,384),(3,37)]),.base (.forbidden [(0,37),(1,384),(2,576)]),.base (.forbidden [(0,528),(1,129),(3,42)]),.base (.forbidden [(0,528),(2,129),(3,42)])]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin11
