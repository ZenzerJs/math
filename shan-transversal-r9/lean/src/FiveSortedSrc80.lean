import FiveSortedSrc79

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5120 : Array Src := #[.base (.forbidden [(0,67),(1,160),(3,260)]),.base (.forbidden [(0,67),(2,160),(1,260)]),.base (.forbidden [(0,67),(2,160),(3,260)]),.base (.forbidden [(1,67),(2,160),(0,260)]),.base (.forbidden [(1,67),(2,160),(3,260)]),.base (.forbidden [(1,67),(3,160),(2,260)]),.base (.forbidden [(2,67),(1,160),(0,260)]),.base (.forbidden [(2,67),(1,160),(3,260)])]
private theorem ok5120 : sourceBatch canon pool i pins db 5120 t5120=true := by decide +kernel
theorem src5128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5128 := sourceExtend h (src5120 h) ok5120
private def t5128 : Array Src := #[.base (.forbidden [(2,67),(3,160),(0,260)]),.base (.forbidden [(2,67),(3,160),(1,260)]),.base (.forbidden [(3,67),(0,160),(1,260)]),.base (.forbidden [(3,67),(1,160),(0,260)]),.base (.forbidden [(3,67),(1,160),(2,260)]),.base (.forbidden [(3,67),(2,160),(0,260)]),.base (.forbidden [(3,67),(2,160),(1,260)]),.base (.forbidden [(0,67),(1,160),(2,264)])]
private theorem ok5128 : sourceBatch canon pool i pins db 5128 t5128=true := by decide +kernel
theorem src5136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5136 := sourceExtend h (src5128 h) ok5128
private def t5136 : Array Src := #[.base (.forbidden [(0,67),(1,160),(3,264)]),.base (.forbidden [(0,67),(2,160),(1,264)]),.base (.forbidden [(0,67),(2,160),(3,264)]),.base (.forbidden [(1,67),(2,160),(0,264)]),.base (.forbidden [(1,67),(2,160),(3,264)]),.base (.forbidden [(1,67),(3,160),(0,264)]),.base (.forbidden [(2,67),(1,160),(0,264)]),.base (.forbidden [(2,67),(1,160),(3,264)])]
private theorem ok5136 : sourceBatch canon pool i pins db 5136 t5136=true := by decide +kernel
theorem src5144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5144 := sourceExtend h (src5136 h) ok5136
private def t5144 : Array Src := #[.base (.forbidden [(2,67),(3,160),(0,264)]),.base (.forbidden [(2,67),(3,160),(1,264)]),.base (.forbidden [(3,67),(0,160),(1,264)]),.base (.forbidden [(3,67),(1,160),(0,264)]),.base (.forbidden [(3,67),(1,160),(2,264)]),.base (.forbidden [(3,67),(2,160),(0,264)]),.base (.forbidden [(3,67),(2,160),(1,264)]),.base (.forbidden [(0,67),(1,160),(2,272)])]
private theorem ok5144 : sourceBatch canon pool i pins db 5144 t5144=true := by decide +kernel
theorem src5152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5152 := sourceExtend h (src5144 h) ok5144
private def t5152 : Array Src := #[.base (.forbidden [(0,67),(1,160),(3,272)]),.base (.forbidden [(0,67),(2,160),(1,272)]),.base (.forbidden [(0,67),(2,160),(3,272)]),.base (.forbidden [(0,67),(3,160),(1,272)]),.base (.forbidden [(1,67),(2,160),(0,272)]),.base (.forbidden [(1,67),(2,160),(3,272)]),.base (.forbidden [(1,67),(3,160),(0,272)]),.base (.forbidden [(2,67),(1,160),(0,272)])]
private theorem ok5152 : sourceBatch canon pool i pins db 5152 t5152=true := by decide +kernel
theorem src5160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5160 := sourceExtend h (src5152 h) ok5152
private def t5160 : Array Src := #[.base (.forbidden [(2,67),(1,160),(3,272)]),.base (.forbidden [(2,67),(3,160),(0,272)]),.base (.forbidden [(2,67),(3,160),(1,272)]),.base (.forbidden [(3,67),(0,160),(1,272)]),.base (.forbidden [(3,67),(1,160),(0,272)]),.base (.forbidden [(3,67),(1,160),(2,272)]),.base (.forbidden [(3,67),(2,160),(0,272)]),.base (.forbidden [(3,67),(2,160),(1,272)])]
private theorem ok5160 : sourceBatch canon pool i pins db 5160 t5160=true := by decide +kernel
theorem src5168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5168 := sourceExtend h (src5160 h) ok5160
private def t5168 : Array Src := #[.base (.forbidden [(0,67),(1,160),(2,516)]),.base (.forbidden [(0,67),(1,160),(3,516)]),.base (.forbidden [(0,67),(2,160),(1,516)]),.base (.forbidden [(0,67),(2,160),(3,516)]),.base (.forbidden [(1,67),(2,160),(0,516)]),.base (.forbidden [(1,67),(2,160),(3,516)]),.base (.forbidden [(1,67),(3,160),(2,516)]),.base (.forbidden [(2,67),(0,160),(1,516)])]
private theorem ok5168 : sourceBatch canon pool i pins db 5168 t5168=true := by decide +kernel
theorem src5176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5176 := sourceExtend h (src5168 h) ok5168
private def t5176 : Array Src := #[.base (.forbidden [(2,67),(1,160),(0,516)]),.base (.forbidden [(2,67),(3,160),(0,516)]),.base (.forbidden [(2,67),(3,160),(1,516)]),.base (.forbidden [(3,67),(0,160),(1,516)]),.base (.forbidden [(3,67),(1,160),(0,516)]),.base (.forbidden [(3,67),(1,160),(2,516)]),.base (.forbidden [(3,67),(2,160),(0,516)]),.base (.forbidden [(3,67),(2,160),(1,516)])]
private theorem ok5176 : sourceBatch canon pool i pins db 5176 t5176=true := by decide +kernel
theorem src5184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5184 := sourceExtend h (src5176 h) ok5176
end FiveSorted
