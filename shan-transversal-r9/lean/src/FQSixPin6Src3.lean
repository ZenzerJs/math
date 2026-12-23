import FQSixPin6Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin6
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.twoTriples 0 2 42 73),.base (.twoTriples 0 2 70 19),.base (.sameBlock 0 3 96),.base (.sameBlock 0 3 258),.base (.sameBlock 0 3 260),.base (.sameBlock 0 3 264),.base (.twoTriples 0 3 42 37),.base (.twoTriples 0 3 42 70)]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.sameBlock 1 2 129),.base (.sameBlock 1 2 136),.base (.sameBlock 1 2 192),.base (.sameBlock 1 2 257),.base (.sameBlock 1 2 272),.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 384),.base (.twoTriples 1 2 28 19)]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.twoTriples 1 2 37 70),.base (.twoTriples 1 2 37 73),.base (.sameBlock 1 3 96),.base (.sameBlock 1 3 257),.base (.sameBlock 1 3 260),.base (.sameBlock 1 3 264),.base (.twoTriples 1 3 28 73),.base (.twoTriples 1 3 37 73)]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.sameBlock 2 3 257),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 264),.base (.sameBlock 2 3 272),.base (.sameBlock 2 3 544),.base (.twoTriples 2 3 28 73),.base (.twoTriples 2 3 70 42),.base (.twoTriples 2 3 70 73)]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.twoTriples 2 3 73 37),.base (.forbidden [(0,132),(2,19),(3,96)]),.base (.forbidden [(1,136),(2,19),(3,96)]),.base (.forbidden [(0,96),(2,19),(3,260)]),.base (.forbidden [(1,96),(2,19),(3,260)]),.base (.forbidden [(0,96),(2,19),(3,264)]),.base (.forbidden [(1,96),(2,19),(3,264)]),.base (.forbidden [(0,384),(1,96),(2,19)])]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.forbidden [(1,132),(2,19),(3,288)]),.base (.forbidden [(0,132),(2,544),(3,19)]),.base (.forbidden [(1,132),(2,544),(3,19)]),.base (.forbidden [(0,136),(2,19),(3,288)]),.base (.forbidden [(0,136),(2,544),(3,19)]),.base (.forbidden [(1,136),(2,544),(3,19)]),.base (.forbidden [(0,160),(2,19),(3,264)]),.base (.forbidden [(1,260),(2,19),(3,640)])]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.forbidden [(0,264),(2,19),(3,640)]),.base (.forbidden [(1,264),(2,19),(3,640)]),.base (.forbidden [(1,288),(2,19),(3,640)]),.base (.forbidden [(1,320),(2,544),(3,19)]),.base (.forbidden [(0,320),(2,19),(3,640)]),.base (.forbidden [(1,320),(2,19),(3,640)]),.base (.forbidden [(0,384),(2,544),(3,19)]),.base (.forbidden [(1,384),(2,544),(3,19)])]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.forbidden [(0,513),(1,28),(3,96)]),.base (.forbidden [(0,513),(2,28),(3,96)]),.base (.forbidden [(0,28),(1,514),(3,96)]),.base (.forbidden [(1,514),(2,129),(3,28)]),.base (.forbidden [(0,28),(1,129),(2,544)]),.base (.forbidden [(1,129),(2,544),(3,28)]),.base (.forbidden [(0,513),(2,130),(3,28)]),.base (.forbidden [(0,130),(1,28),(2,544)])]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin6
