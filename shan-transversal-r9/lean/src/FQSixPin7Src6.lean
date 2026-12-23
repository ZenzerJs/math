import FQSixPin7Src5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin7
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t384 : Array Src := #[.base (.twoTriples 2 3 19 73),.base (.twoTriples 2 3 28 37),.base (.twoTriples 2 3 28 42),.base (.twoTriples 2 3 37 19),.base (.twoTriples 2 3 37 28),.base (.twoTriples 2 3 42 19),.base (.twoTriples 2 3 42 28),.base (.twoTriples 2 3 42 37)]
private theorem ok384 : sourceBatch canon pool i pins db 384 t384=true := by decide +kernel
theorem src392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 392 := sourceExtend h (src384 h) ok384
private def t392 : Array Src := #[.base (.twoTriples 2 3 42 70),.base (.twoTriples 2 3 70 19),.base (.twoTriples 2 3 70 28),.base (.twoTriples 2 3 70 42),.base (.twoTriples 2 3 70 73),.base (.twoTriples 2 3 73 19),.base (.twoTriples 2 3 73 28),.base (.twoTriples 2 3 73 37)]
private theorem ok392 : sourceBatch canon pool i pins db 392 t392=true := by decide +kernel
theorem src400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 400 := sourceExtend h (src392 h) ok392
private def t400 : Array Src := #[.base (.twoTriples 2 3 73 70),.base (.forbidden [(0,96),(2,640),(3,19)]),.base (.forbidden [(1,96),(2,640),(3,19)]),.base (.forbidden [(0,96),(2,19),(3,768)]),.base (.forbidden [(1,96),(2,19),(3,768)]),.base (.forbidden [(0,264),(2,19),(3,132)]),.base (.forbidden [(1,264),(2,19),(3,132)]),.base (.forbidden [(0,288),(2,19),(3,132)])]
private theorem ok400 : sourceBatch canon pool i pins db 400 t400=true := by decide +kernel
theorem src408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 408 := sourceExtend h (src400 h) ok400
private def t408 : Array Src := #[.base (.forbidden [(1,288),(2,19),(3,132)]),.base (.forbidden [(0,132),(2,19),(3,768)]),.base (.forbidden [(1,132),(2,19),(3,768)]),.base (.forbidden [(0,260),(2,19),(3,136)]),.base (.forbidden [(0,288),(2,19),(3,136)]),.base (.forbidden [(1,288),(2,19),(3,136)]),.base (.forbidden [(1,320),(2,19),(3,136)]),.base (.forbidden [(1,136),(2,320),(3,19)])]
private theorem ok408 : sourceBatch canon pool i pins db 408 t408=true := by decide +kernel
theorem src416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 416 := sourceExtend h (src408 h) ok408
private def t416 : Array Src := #[.base (.forbidden [(0,136),(2,19),(3,768)]),.base (.forbidden [(1,136),(2,19),(3,768)]),.base (.forbidden [(1,260),(2,19),(3,160)]),.base (.forbidden [(1,160),(2,260),(3,19)]),.base (.forbidden [(0,160),(2,19),(3,768)]),.base (.forbidden [(1,160),(2,19),(3,768)]),.base (.forbidden [(0,260),(2,19),(3,192)]),.base (.forbidden [(0,192),(2,260),(3,19)])]
private theorem ok416 : sourceBatch canon pool i pins db 416 t416=true := by decide +kernel
theorem src424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 424 := sourceExtend h (src416 h) ok416
private def t424 : Array Src := #[.base (.forbidden [(0,192),(2,19),(3,768)]),.base (.forbidden [(1,192),(2,19),(3,768)]),.base (.forbidden [(0,260),(2,640),(3,19)]),.base (.forbidden [(1,260),(2,640),(3,19)]),.base (.forbidden [(0,264),(2,640),(3,19)]),.base (.forbidden [(1,264),(2,640),(3,19)]),.base (.forbidden [(0,288),(2,640),(3,19)]),.base (.forbidden [(1,288),(2,640),(3,19)])]
private theorem ok424 : sourceBatch canon pool i pins db 424 t424=true := by decide +kernel
theorem src432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 432 := sourceExtend h (src424 h) ok424
private def t432 : Array Src := #[.base (.forbidden [(0,320),(2,640),(3,19)]),.base (.forbidden [(1,320),(2,640),(3,19)]),.base (.forbidden [(0,513),(1,28),(2,96)]),.base (.forbidden [(0,513),(1,28),(3,96)]),.base (.forbidden [(0,513),(1,96),(2,28)]),.base (.forbidden [(0,513),(2,28),(3,96)]),.base (.forbidden [(0,513),(1,96),(3,28)]),.base (.forbidden [(0,513),(2,96),(3,28)])]
private theorem ok432 : sourceBatch canon pool i pins db 432 t432=true := by decide +kernel
theorem src440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 440 := sourceExtend h (src432 h) ok432
private def t440 : Array Src := #[.base (.forbidden [(0,28),(1,514),(2,96)]),.base (.forbidden [(0,28),(1,514),(3,96)]),.base (.forbidden [(0,96),(1,514),(2,28)]),.base (.forbidden [(0,96),(1,514),(3,28)]),.base (.forbidden [(0,28),(1,96),(2,640)]),.base (.forbidden [(0,96),(1,28),(2,640)]),.base (.forbidden [(0,28),(1,514),(3,129)]),.base (.forbidden [(0,28),(1,129),(3,768)])]
private theorem ok440 : sourceBatch canon pool i pins db 440 t440=true := by decide +kernel
theorem src448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 448 := sourceExtend h (src440 h) ok440
end FQSixPin7
