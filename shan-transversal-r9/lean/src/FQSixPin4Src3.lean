import FQSixPin4Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin4
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.sameRow 3 516 640),.base (.sameRow 3 520 640),.base (.sameRow 3 544 640),.base (.sameRow 3 576 640),.base (.sameRow 3 640 768),.base (.sameBlock 0 1 80),.base (.sameBlock 0 1 96),.base (.sameBlock 0 1 132)]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.sameBlock 0 1 136),.base (.sameBlock 0 1 144),.base (.sameBlock 0 1 160),.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 288),.base (.sameBlock 0 1 320),.base (.sameBlock 0 1 384),.base (.twoTriples 0 1 28 37)]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.twoTriples 0 1 70 37),.base (.twoTriples 0 1 70 73),.base (.sameBlock 0 2 130),.base (.sameBlock 0 2 132),.base (.sameBlock 0 2 136),.base (.sameBlock 0 2 160),.base (.sameBlock 0 2 192),.base (.sameBlock 0 2 288)]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.sameBlock 0 2 320),.base (.sameBlock 0 2 384),.base (.twoTriples 0 2 28 37),.base (.twoTriples 0 2 28 42),.base (.twoTriples 0 2 28 73),.base (.twoTriples 0 2 42 37),.base (.twoTriples 0 2 42 73),.base (.twoTriples 0 2 70 37)]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.twoTriples 0 2 70 73),.base (.sameBlock 0 3 80),.base (.sameBlock 0 3 258),.base (.sameBlock 0 3 264),.base (.sameBlock 0 3 272),.base (.twoTriples 0 3 28 37),.base (.twoTriples 0 3 28 42),.base (.twoTriples 0 3 42 70)]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.twoTriples 0 3 70 42),.base (.twoTriples 0 3 70 73),.base (.sameBlock 1 2 129),.base (.sameBlock 1 2 132),.base (.sameBlock 1 2 136),.base (.sameBlock 1 2 160),.base (.sameBlock 1 2 192),.base (.sameBlock 1 2 288)]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.sameBlock 1 2 320),.base (.sameBlock 1 2 384),.base (.twoTriples 1 2 28 70),.base (.twoTriples 1 2 28 73),.base (.twoTriples 1 2 37 70),.base (.twoTriples 1 2 73 42),.base (.sameBlock 1 3 257),.base (.sameBlock 1 3 260)]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.twoTriples 1 3 28 73),.base (.twoTriples 1 3 37 70),.base (.twoTriples 1 3 37 73),.base (.twoTriples 1 3 73 37),.base (.sameBlock 2 3 257),.base (.sameBlock 2 3 258),.base (.sameBlock 2 3 260),.base (.sameBlock 2 3 264)]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin4
