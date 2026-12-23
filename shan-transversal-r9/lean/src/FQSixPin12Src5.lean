import FQSixPin12Src4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin12
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t320 : Array Src := #[.base (.twoTriples 2 3 19 37),.base (.twoTriples 2 3 19 42),.base (.twoTriples 2 3 19 70),.base (.twoTriples 2 3 19 73),.base (.twoTriples 2 3 28 19),.base (.twoTriples 2 3 28 37),.base (.twoTriples 2 3 28 42),.base (.twoTriples 2 3 28 70)]
private theorem ok320 : sourceBatch canon pool i pins db 320 t320=true := by decide +kernel
theorem src328 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 328 := sourceExtend h (src320 h) ok320
private def t328 : Array Src := #[.base (.twoTriples 2 3 28 73),.base (.twoTriples 2 3 37 19),.base (.twoTriples 2 3 37 28),.base (.twoTriples 2 3 37 42),.base (.twoTriples 2 3 37 70),.base (.twoTriples 2 3 37 73),.base (.twoTriples 2 3 42 19),.base (.twoTriples 2 3 42 28)]
private theorem ok328 : sourceBatch canon pool i pins db 328 t328=true := by decide +kernel
theorem src336 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 336 := sourceExtend h (src328 h) ok328
private def t336 : Array Src := #[.base (.twoTriples 2 3 42 37),.base (.twoTriples 2 3 42 70),.base (.twoTriples 2 3 70 19),.base (.twoTriples 2 3 70 28),.base (.twoTriples 2 3 70 37),.base (.twoTriples 2 3 70 42),.base (.twoTriples 2 3 70 73),.base (.twoTriples 2 3 73 19)]
private theorem ok336 : sourceBatch canon pool i pins db 336 t336=true := by decide +kernel
theorem src344 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 344 := sourceExtend h (src336 h) ok336
private def t344 : Array Src := #[.base (.twoTriples 2 3 73 28),.base (.twoTriples 2 3 73 37),.base (.twoTriples 2 3 73 70),.base (.forbidden [(0,96),(1,19),(3,136)]),.base (.forbidden [(1,19),(2,96),(3,136)]),.base (.forbidden [(1,19),(2,264),(3,96)]),.base (.forbidden [(0,96),(1,19),(2,640)]),.base (.forbidden [(1,19),(2,640),(3,96)])]
private theorem ok344 : sourceBatch canon pool i pins db 344 t344=true := by decide +kernel
theorem src352 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 352 := sourceExtend h (src344 h) ok344
private def t352 : Array Src := #[.base (.forbidden [(0,132),(1,544),(2,19)]),.base (.forbidden [(1,544),(2,19),(3,132)]),.base (.forbidden [(0,132),(1,544),(3,19)]),.base (.forbidden [(0,132),(1,19),(3,768)]),.base (.forbidden [(1,132),(2,19),(3,768)]),.base (.forbidden [(1,136),(2,288),(3,19)]),.base (.forbidden [(0,136),(1,544),(2,19)]),.base (.forbidden [(1,544),(2,19),(3,136)])]
private theorem ok352 : sourceBatch canon pool i pins db 352 t352=true := by decide +kernel
theorem src360 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 360 := sourceExtend h (src352 h) ok352
private def t360 : Array Src := #[.base (.forbidden [(0,136),(1,544),(3,19)]),.base (.forbidden [(0,136),(1,19),(3,768)]),.base (.forbidden [(1,544),(2,19),(3,192)]),.base (.forbidden [(0,192),(1,19),(3,768)]),.base (.forbidden [(0,260),(1,544),(2,19)]),.base (.forbidden [(0,260),(1,544),(3,19)]),.base (.forbidden [(1,544),(2,260),(3,19)]),.base (.forbidden [(0,260),(1,19),(2,640)])]
private theorem ok360 : sourceBatch canon pool i pins db 360 t360=true := by decide +kernel
theorem src368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 368 := sourceExtend h (src360 h) ok360
private def t368 : Array Src := #[.base (.forbidden [(1,260),(2,640),(3,19)]),.base (.forbidden [(0,264),(1,544),(2,19)]),.base (.forbidden [(0,264),(1,544),(3,19)]),.base (.forbidden [(1,544),(2,264),(3,19)]),.base (.forbidden [(0,264),(1,19),(2,640)]),.base (.forbidden [(1,264),(2,640),(3,19)]),.base (.forbidden [(0,288),(2,640),(3,19)]),.base (.forbidden [(0,320),(1,544),(3,19)])]
private theorem ok368 : sourceBatch canon pool i pins db 368 t368=true := by decide +kernel
theorem src376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 376 := sourceExtend h (src368 h) ok368
private def t376 : Array Src := #[.base (.forbidden [(1,544),(2,320),(3,19)]),.base (.forbidden [(0,320),(1,19),(2,640)]),.base (.forbidden [(0,384),(1,544),(3,19)]),.base (.forbidden [(0,96),(1,28),(2,640)]),.base (.forbidden [(1,28),(2,640),(3,96)]),.base (.forbidden [(1,28),(2,96),(3,768)]),.base (.forbidden [(1,129),(2,288),(3,28)]),.base (.forbidden [(0,129),(1,544),(2,28)])]
private theorem ok376 : sourceBatch canon pool i pins db 376 t376=true := by decide +kernel
theorem src384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 384 := sourceExtend h (src376 h) ok376
end FQSixPin12
