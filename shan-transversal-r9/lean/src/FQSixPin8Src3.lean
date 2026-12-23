import FQSixPin8Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin8
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.forbidden [(1,132),(2,258),(3,48)]),.base (.forbidden [(1,258),(2,132),(3,48)]),.base (.forbidden [(0,48),(1,257),(2,136)]),.base (.forbidden [(0,513),(1,136),(3,48)]),.base (.forbidden [(0,513),(2,136),(3,48)]),.base (.forbidden [(0,70),(1,129),(2,544)]),.base (.forbidden [(0,513),(1,136),(2,70)]),.base (.forbidden [(0,70),(1,528),(3,136)])]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.forbidden [(0,70),(1,136),(2,544)]),.base (.forbidden [(0,70),(1,528),(3,264)]),.base (.forbidden [(0,264),(1,70),(2,544)]),.base (.forbidden [(0,513),(1,70),(3,272)]),.base (.forbidden [(0,513),(1,70),(3,384)]),.base (.forbidden [(0,513),(1,384),(2,70)]),.base (.forbidden [(0,513),(2,70),(3,384)]),.base (.forbidden [(0,70),(1,528),(3,384)])]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.forbidden [(0,384),(1,528),(2,70)]),.base (.forbidden [(0,70),(1,384),(2,544)]),.base (.forbidden [(0,384),(1,70),(2,544)]),.base (.forbidden [(1,528),(2,73),(3,258)]),.base (.forbidden [(0,384),(1,528),(2,73)]),.base (.forbidden [(0,384),(1,73),(2,544)]),.base (.forbidden [(0,80),(1,129),(3,260)]),.base (.forbidden [(0,80),(1,130),(3,264)])]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.forbidden [(0,80),(1,264),(3,130)]),.base (.forbidden [(1,130),(2,80),(3,264)]),.base (.forbidden [(0,80),(1,132),(3,257)]),.base (.forbidden [(0,513),(1,132),(2,80)]),.base (.forbidden [(0,80),(1,136),(3,258)]),.base (.forbidden [(1,136),(2,80),(3,258)]),.base (.forbidden [(0,513),(2,80),(3,260)]),.base (.forbidden [(0,96),(2,129),(3,258)])]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.forbidden [(0,96),(2,130),(3,257)]),.base (.forbidden [(0,513),(1,96),(2,130)]),.base (.forbidden [(0,96),(2,132),(3,264)]),.base (.forbidden [(0,96),(2,264),(3,132)]),.base (.forbidden [(1,96),(2,132),(3,264)]),.base (.forbidden [(0,96),(2,136),(3,260)]),.base (.forbidden [(0,96),(2,260),(3,136)]),.base (.forbidden [(1,96),(2,136),(3,260)])]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.forbidden [(1,96),(2,260),(3,136)]),.base (.forbidden [(0,513),(1,96),(2,258)]),.base (.forbidden [(0,513),(1,96),(3,258)]),.base (.forbidden [(0,258),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,258)]),.base (.forbidden [(0,258),(2,544),(3,129)]),.base (.forbidden [(1,129),(2,258),(3,576)]),.base (.forbidden [(0,258),(2,129),(3,576)])]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.forbidden [(0,260),(1,528),(2,129)]),.base (.forbidden [(1,528),(2,129),(3,260)]),.base (.forbidden [(0,260),(1,528),(3,129)]),.base (.forbidden [(1,528),(2,260),(3,129)]),.base (.forbidden [(0,260),(1,129),(3,576)]),.base (.forbidden [(1,129),(2,260),(3,576)]),.base (.forbidden [(0,264),(1,528),(2,129)]),.base (.forbidden [(1,528),(2,129),(3,264)])]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.forbidden [(0,264),(1,528),(3,129)]),.base (.forbidden [(0,264),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,264)]),.base (.forbidden [(1,264),(2,544),(3,129)]),.base (.forbidden [(0,272),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,272)]),.base (.forbidden [(0,272),(2,544),(3,129)]),.base (.forbidden [(1,129),(2,272),(3,576)])]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin8
