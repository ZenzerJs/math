import FiveSortedSrc156

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t10048 : Array Src := #[.order 1 2 144 136,.order 1 2 160 136,.order 1 2 192 136,.order 1 2 384 136,.order 1 2 640 136,.order 1 2 160 144,.order 1 2 192 144,.order 1 2 384 144]
private theorem ok10048 : sourceBatch canon pool i pins db 10048 t10048=true := by decide +kernel
theorem src10056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10056 := sourceExtend h (src10048 h) ok10048
private def t10056 : Array Src := #[.order 1 2 640 144,.order 1 2 192 160,.order 1 2 384 160,.order 1 2 640 160,.order 1 2 384 192,.order 1 2 640 192,.order 1 2 640 384,.order 1 3 130 129]
private theorem ok10056 : sourceBatch canon pool i pins db 10056 t10056=true := by decide +kernel
theorem src10064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10064 := sourceExtend h (src10056 h) ok10056
private def t10064 : Array Src := #[.order 1 3 132 129,.order 1 3 136 129,.order 1 3 144 129,.order 1 3 160 129,.order 1 3 192 129,.order 1 3 384 129,.order 1 3 132 130,.order 1 3 136 130]
private theorem ok10064 : sourceBatch canon pool i pins db 10064 t10064=true := by decide +kernel
theorem src10072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10072 := sourceExtend h (src10064 h) ok10064
private def t10072 : Array Src := #[.order 1 3 144 130,.order 1 3 160 130,.order 1 3 192 130,.order 1 3 384 130,.order 1 3 640 130,.order 1 3 136 132,.order 1 3 144 132,.order 1 3 160 132]
private theorem ok10072 : sourceBatch canon pool i pins db 10072 t10072=true := by decide +kernel
theorem src10080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10080 := sourceExtend h (src10072 h) ok10072
private def t10080 : Array Src := #[.order 1 3 192 132,.order 1 3 384 132,.order 1 3 144 136,.order 1 3 160 136,.order 1 3 192 136,.order 1 3 384 136,.order 1 3 640 136,.order 1 3 160 144]
private theorem ok10080 : sourceBatch canon pool i pins db 10080 t10080=true := by decide +kernel
theorem src10088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10088 := sourceExtend h (src10080 h) ok10080
private def t10088 : Array Src := #[.order 1 3 192 144,.order 1 3 384 144,.order 1 3 640 144,.order 1 3 192 160,.order 1 3 384 160,.order 1 3 640 160,.order 1 3 384 192,.order 1 3 640 192]
private theorem ok10088 : sourceBatch canon pool i pins db 10088 t10088=true := by decide +kernel
theorem src10096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10096 := sourceExtend h (src10088 h) ok10088
private def t10096 : Array Src := #[.order 1 3 640 384,.order 2 3 132 129,.order 2 3 160 129,.order 2 3 192 129,.order 2 3 384 129,.order 2 3 640 129,.order 2 3 132 130,.order 2 3 136 130]
private theorem ok10096 : sourceBatch canon pool i pins db 10096 t10096=true := by decide +kernel
theorem src10104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10104 := sourceExtend h (src10096 h) ok10096
private def t10104 : Array Src := #[.order 2 3 144 130,.order 2 3 160 130,.order 2 3 192 130,.order 2 3 384 130,.order 2 3 640 130,.order 2 3 136 132,.order 2 3 144 132,.order 2 3 160 132]
private theorem ok10104 : sourceBatch canon pool i pins db 10104 t10104=true := by decide +kernel
theorem src10112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 10112 := sourceExtend h (src10104 h) ok10104
end FiveSorted
