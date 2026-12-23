import FQSixPin10Src2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQSixPin10
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t192 : Array Src := #[.base (.sameRow 3 37 129),.base (.sameRow 3 37 132),.base (.sameRow 3 37 160),.base (.sameRow 3 42 70),.base (.sameRow 3 42 130),.base (.sameRow 3 42 160),.base (.sameRow 3 48 80),.base (.sameRow 3 48 96)]
private theorem ok192 : sourceBatch canon pool i pins db 192 t192=true := by decide +kernel
theorem src200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 200 := sourceExtend h (src192 h) ok192
private def t200 : Array Src := #[.base (.sameRow 3 48 144),.base (.sameRow 3 48 160),.base (.sameRow 3 70 73),.base (.sameRow 3 70 192),.base (.sameRow 3 73 96),.base (.sameRow 3 73 129),.base (.sameRow 3 73 136),.base (.sameRow 3 73 192)]
private theorem ok200 : sourceBatch canon pool i pins db 200 t200=true := by decide +kernel
theorem src208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 208 := sourceExtend h (src200 h) ok200
private def t208 : Array Src := #[.base (.sameRow 3 80 96),.base (.sameRow 3 96 160),.base (.sameRow 3 96 192),.base (.sameRow 3 130 132),.base (.sameRow 3 130 136),.base (.sameRow 3 130 160),.base (.sameRow 3 130 192),.base (.sameRow 3 132 144)]
private theorem ok208 : sourceBatch canon pool i pins db 208 t208=true := by decide +kernel
theorem src216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 216 := sourceExtend h (src208 h) ok208
private def t216 : Array Src := #[.base (.sameRow 3 132 192),.base (.sameRow 3 136 144),.base (.sameRow 3 136 160),.base (.sameRow 3 136 192),.base (.sameRow 3 144 160),.base (.sameRow 3 160 192),.base (.sameRow 3 258 768),.base (.sameRow 3 260 768)]
private theorem ok216 : sourceBatch canon pool i pins db 216 t216=true := by decide +kernel
theorem src224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 224 := sourceExtend h (src216 h) ok216
private def t224 : Array Src := #[.base (.sameRow 3 264 768),.base (.sameRow 3 272 768),.base (.sameRow 3 288 768),.base (.sameRow 3 320 768),.base (.sameRow 3 384 768),.base (.sameRow 3 514 768),.base (.sameRow 3 516 768),.base (.sameRow 3 520 768)]
private theorem ok224 : sourceBatch canon pool i pins db 224 t224=true := by decide +kernel
theorem src232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 232 := sourceExtend h (src224 h) ok224
private def t232 : Array Src := #[.base (.sameRow 3 544 768),.base (.sameRow 3 576 768),.base (.sameBlock 0 1 160),.base (.sameBlock 0 1 192),.base (.sameBlock 0 1 320),.base (.twoTriples 0 1 28 37),.base (.twoTriples 0 1 28 42),.base (.twoTriples 0 1 28 70)]
private theorem ok232 : sourceBatch canon pool i pins db 232 t232=true := by decide +kernel
theorem src240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 240 := sourceExtend h (src232 h) ok232
private def t240 : Array Src := #[.base (.twoTriples 0 1 28 73),.base (.twoTriples 0 1 42 37),.base (.twoTriples 0 1 42 70),.base (.twoTriples 0 1 42 73),.base (.twoTriples 0 1 70 37),.base (.twoTriples 0 1 70 42),.base (.twoTriples 0 1 70 73),.base (.sameBlock 0 2 96)]
private theorem ok240 : sourceBatch canon pool i pins db 240 t240=true := by decide +kernel
theorem src248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 248 := sourceExtend h (src240 h) ok240
private def t248 : Array Src := #[.base (.sameBlock 0 2 260),.base (.sameBlock 0 2 264),.base (.twoTriples 0 2 28 19),.base (.twoTriples 0 2 28 42),.base (.twoTriples 0 2 28 70),.base (.twoTriples 0 2 42 19),.base (.twoTriples 0 2 42 37),.base (.twoTriples 0 2 42 70)]
private theorem ok248 : sourceBatch canon pool i pins db 248 t248=true := by decide +kernel
theorem src256 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 256 := sourceExtend h (src248 h) ok248
end FQSixPin10
