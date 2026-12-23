import FiveSortedSrc155

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9984 : Array Src := #[.order 0 2 384 136,.order 0 2 640 136,.order 0 2 160 144,.order 0 2 192 144,.order 0 2 384 144,.order 0 2 640 144,.order 0 2 192 160,.order 0 2 384 160]
private theorem ok9984 : sourceBatch canon pool i pins db 9984 t9984=true := by decide +kernel
theorem src9992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9992 := sourceExtend h (src9984 h) ok9984
private def t9992 : Array Src := #[.order 0 2 640 160,.order 0 2 384 192,.order 0 2 640 192,.order 0 2 640 384,.order 0 3 130 129,.order 0 3 132 129,.order 0 3 136 129,.order 0 3 144 129]
private theorem ok9992 : sourceBatch canon pool i pins db 9992 t9992=true := by decide +kernel
theorem src10000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10000 := sourceExtend h (src9992 h) ok9992
private def t10000 : Array Src := #[.order 0 3 160 129,.order 0 3 192 129,.order 0 3 384 129,.order 0 3 640 129,.order 0 3 132 130,.order 0 3 144 130,.order 0 3 160 130,.order 0 3 136 132]
private theorem ok10000 : sourceBatch canon pool i pins db 10000 t10000=true := by decide +kernel
theorem src10008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10008 := sourceExtend h (src10000 h) ok10000
private def t10008 : Array Src := #[.order 0 3 144 132,.order 0 3 160 132,.order 0 3 192 132,.order 0 3 384 132,.order 0 3 640 132,.order 0 3 144 136,.order 0 3 160 136,.order 0 3 192 136]
private theorem ok10008 : sourceBatch canon pool i pins db 10008 t10008=true := by decide +kernel
theorem src10016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10016 := sourceExtend h (src10008 h) ok10008
private def t10016 : Array Src := #[.order 0 3 384 136,.order 0 3 640 136,.order 0 3 160 144,.order 0 3 192 144,.order 0 3 384 144,.order 0 3 640 144,.order 0 3 192 160,.order 0 3 384 160]
private theorem ok10016 : sourceBatch canon pool i pins db 10016 t10016=true := by decide +kernel
theorem src10024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10024 := sourceExtend h (src10016 h) ok10016
private def t10024 : Array Src := #[.order 0 3 640 160,.order 0 3 384 192,.order 0 3 640 192,.order 1 2 130 129,.order 1 2 132 129,.order 1 2 136 129,.order 1 2 144 129,.order 1 2 160 129]
private theorem ok10024 : sourceBatch canon pool i pins db 10024 t10024=true := by decide +kernel
theorem src10032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10032 := sourceExtend h (src10024 h) ok10024
private def t10032 : Array Src := #[.order 1 2 192 129,.order 1 2 384 129,.order 1 2 640 129,.order 1 2 132 130,.order 1 2 136 130,.order 1 2 144 130,.order 1 2 160 130,.order 1 2 192 130]
private theorem ok10032 : sourceBatch canon pool i pins db 10032 t10032=true := by decide +kernel
theorem src10040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10040 := sourceExtend h (src10032 h) ok10032
private def t10040 : Array Src := #[.order 1 2 384 130,.order 1 2 640 130,.order 1 2 136 132,.order 1 2 144 132,.order 1 2 160 132,.order 1 2 192 132,.order 1 2 384 132,.order 1 2 640 132]
private theorem ok10040 : sourceBatch canon pool i pins db 10040 t10040=true := by decide +kernel
theorem src10048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10048 := sourceExtend h (src10040 h) ok10040
end FiveSorted
