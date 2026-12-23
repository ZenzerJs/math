import FiveSortedSrc80

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5184 : Array Src := #[.base (.forbidden [(0,67),(1,160),(2,520)]),.base (.forbidden [(0,67),(1,160),(3,520)]),.base (.forbidden [(0,67),(2,160),(1,520)]),.base (.forbidden [(0,67),(2,160),(3,520)]),.base (.forbidden [(0,67),(3,160),(2,520)]),.base (.forbidden [(1,67),(2,160),(0,520)]),.base (.forbidden [(1,67),(2,160),(3,520)]),.base (.forbidden [(1,67),(3,160),(0,520)])]
private theorem ok5184 : sourceBatch canon pool i pins db 5184 t5184=true := by decide +kernel
theorem src5192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5192 := sourceExtend h (src5184 h) ok5184
private def t5192 : Array Src := #[.base (.forbidden [(2,67),(0,160),(1,520)]),.base (.forbidden [(2,67),(1,160),(0,520)]),.base (.forbidden [(2,67),(3,160),(0,520)]),.base (.forbidden [(2,67),(3,160),(1,520)]),.base (.forbidden [(3,67),(0,160),(1,520)]),.base (.forbidden [(3,67),(0,160),(2,520)]),.base (.forbidden [(3,67),(1,160),(0,520)]),.base (.forbidden [(3,67),(1,160),(2,520)])]
private theorem ok5192 : sourceBatch canon pool i pins db 5192 t5192=true := by decide +kernel
theorem src5200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5200 := sourceExtend h (src5192 h) ok5192
private def t5200 : Array Src := #[.base (.forbidden [(3,67),(2,160),(0,520)]),.base (.forbidden [(3,67),(2,160),(1,520)]),.base (.forbidden [(0,67),(1,160),(2,528)]),.base (.forbidden [(0,67),(1,160),(3,528)]),.base (.forbidden [(0,67),(2,160),(1,528)]),.base (.forbidden [(0,67),(2,160),(3,528)]),.base (.forbidden [(0,67),(3,160),(1,528)]),.base (.forbidden [(0,67),(3,160),(2,528)])]
private theorem ok5200 : sourceBatch canon pool i pins db 5200 t5200=true := by decide +kernel
theorem src5208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5208 := sourceExtend h (src5200 h) ok5200
private def t5208 : Array Src := #[.base (.forbidden [(1,67),(0,160),(2,528)]),.base (.forbidden [(1,67),(2,160),(0,528)]),.base (.forbidden [(1,67),(2,160),(3,528)]),.base (.forbidden [(1,67),(3,160),(0,528)]),.base (.forbidden [(1,67),(3,160),(2,528)]),.base (.forbidden [(2,67),(0,160),(1,528)]),.base (.forbidden [(2,67),(1,160),(0,528)]),.base (.forbidden [(2,67),(3,160),(1,528)])]
private theorem ok5208 : sourceBatch canon pool i pins db 5208 t5208=true := by decide +kernel
theorem src5216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5216 := sourceExtend h (src5208 h) ok5208
private def t5216 : Array Src := #[.base (.forbidden [(3,67),(1,160),(0,528)]),.base (.forbidden [(3,67),(1,160),(2,528)]),.base (.forbidden [(3,67),(2,160),(0,528)]),.base (.forbidden [(3,67),(2,160),(1,528)]),.base (.forbidden [(0,67),(1,160),(2,768)]),.base (.forbidden [(0,67),(2,160),(1,768)]),.base (.forbidden [(0,67),(3,160),(2,768)]),.base (.forbidden [(1,67),(2,160),(0,768)])]
private theorem ok5216 : sourceBatch canon pool i pins db 5216 t5216=true := by decide +kernel
theorem src5224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5224 := sourceExtend h (src5216 h) ok5216
private def t5224 : Array Src := #[.base (.forbidden [(1,67),(2,160),(3,768)]),.base (.forbidden [(1,67),(3,160),(0,768)]),.base (.forbidden [(1,67),(3,160),(2,768)]),.base (.forbidden [(2,67),(0,160),(1,768)]),.base (.forbidden [(2,67),(1,160),(0,768)]),.base (.forbidden [(2,67),(3,160),(0,768)]),.base (.forbidden [(2,67),(3,160),(1,768)]),.base (.forbidden [(3,67),(0,160),(1,768)])]
private theorem ok5224 : sourceBatch canon pool i pins db 5224 t5224=true := by decide +kernel
theorem src5232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5232 := sourceExtend h (src5224 h) ok5224
private def t5232 : Array Src := #[.base (.forbidden [(3,67),(1,160),(0,768)]),.base (.forbidden [(3,67),(1,160),(2,768)]),.base (.forbidden [(3,67),(2,160),(0,768)]),.base (.forbidden [(3,67),(2,160),(1,768)]),.base (.forbidden [(0,67),(3,260),(2,520)]),.base (.forbidden [(1,67),(0,260),(2,520)]),.base (.forbidden [(1,67),(0,260),(3,520)]),.base (.forbidden [(1,67),(2,260),(0,520)])]
private theorem ok5232 : sourceBatch canon pool i pins db 5232 t5232=true := by decide +kernel
theorem src5240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5240 := sourceExtend h (src5232 h) ok5232
private def t5240 : Array Src := #[.base (.forbidden [(1,67),(3,260),(2,520)]),.base (.forbidden [(2,67),(0,260),(1,520)]),.base (.forbidden [(2,67),(0,260),(3,520)]),.base (.forbidden [(2,67),(1,260),(0,520)]),.base (.forbidden [(2,67),(1,260),(3,520)]),.base (.forbidden [(2,67),(3,260),(1,520)]),.base (.forbidden [(3,67),(0,260),(2,520)]),.base (.forbidden [(3,67),(1,260),(2,520)])]
private theorem ok5240 : sourceBatch canon pool i pins db 5240 t5240=true := by decide +kernel
theorem src5248 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5248 := sourceExtend h (src5240 h) ok5240
end FiveSorted
