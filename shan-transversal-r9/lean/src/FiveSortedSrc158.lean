import FiveSortedSrc157

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t10112 : Array Src := #[.order 2 3 192 132,.order 2 3 384 132,.order 2 3 640 132,.order 2 3 144 136,.order 2 3 160 136,.order 2 3 192 136,.order 2 3 384 136,.order 2 3 640 136]
private theorem ok10112 : sourceBatch canon pool i pins db 10112 t10112=true := by decide +kernel
theorem src10120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10120 := sourceExtend h (src10112 h) ok10112
private def t10120 : Array Src := #[.order 2 3 160 144,.order 2 3 192 144,.order 2 3 384 144,.order 2 3 640 144,.order 2 3 192 160,.order 2 3 384 160,.order 2 3 640 160,.order 2 3 384 192]
private theorem ok10120 : sourceBatch canon pool i pins db 10120 t10120=true := by decide +kernel
theorem src10128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10128 := sourceExtend h (src10120 h) ok10120
private def t10128 : Array Src := #[.order 2 3 640 192,.order 2 3 640 384]
private theorem ok10128 : sourceBatch canon pool i pins db 10128 t10128=true := by decide +kernel
theorem src10130 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10130 := sourceExtend h (src10128 h) ok10128
end FiveSorted
