import FiveSortedSrc77

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4992 : Array Src := #[.base (.forbidden [(0,67),(1,144),(2,260)]),.base (.forbidden [(0,67),(1,144),(3,260)]),.base (.forbidden [(0,67),(2,144),(1,260)]),.base (.forbidden [(1,67),(0,144),(2,260)]),.base (.forbidden [(1,67),(0,144),(3,260)]),.base (.forbidden [(1,67),(2,144),(0,260)]),.base (.forbidden [(1,67),(2,144),(3,260)]),.base (.forbidden [(2,67),(0,144),(3,260)])]
private theorem ok4992 : sourceBatch canon pool i pins db 4992 t4992=true := by decide +kernel
theorem src5000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5000 := sourceExtend h (src4992 h) ok4992
private def t5000 : Array Src := #[.base (.forbidden [(2,67),(1,144),(0,260)]),.base (.forbidden [(2,67),(1,144),(3,260)]),.base (.forbidden [(2,67),(3,144),(0,260)]),.base (.forbidden [(2,67),(3,144),(1,260)]),.base (.forbidden [(3,67),(0,144),(1,260)]),.base (.forbidden [(3,67),(1,144),(0,260)]),.base (.forbidden [(3,67),(1,144),(2,260)]),.base (.forbidden [(3,67),(2,144),(0,260)])]
private theorem ok5000 : sourceBatch canon pool i pins db 5000 t5000=true := by decide +kernel
theorem src5008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5008 := sourceExtend h (src5000 h) ok5000
private def t5008 : Array Src := #[.base (.forbidden [(3,67),(2,144),(1,260)]),.base (.forbidden [(0,67),(1,144),(2,264)]),.base (.forbidden [(0,67),(1,144),(3,264)]),.base (.forbidden [(0,67),(2,144),(3,264)]),.base (.forbidden [(1,67),(0,144),(2,264)]),.base (.forbidden [(1,67),(0,144),(3,264)]),.base (.forbidden [(1,67),(2,144),(0,264)]),.base (.forbidden [(1,67),(2,144),(3,264)])]
private theorem ok5008 : sourceBatch canon pool i pins db 5008 t5008=true := by decide +kernel
theorem src5016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5016 := sourceExtend h (src5008 h) ok5008
private def t5016 : Array Src := #[.base (.forbidden [(1,67),(3,144),(0,264)]),.base (.forbidden [(2,67),(0,144),(3,264)]),.base (.forbidden [(2,67),(1,144),(0,264)]),.base (.forbidden [(2,67),(1,144),(3,264)]),.base (.forbidden [(2,67),(3,144),(0,264)]),.base (.forbidden [(2,67),(3,144),(1,264)]),.base (.forbidden [(3,67),(0,144),(1,264)]),.base (.forbidden [(3,67),(1,144),(0,264)])]
private theorem ok5016 : sourceBatch canon pool i pins db 5016 t5016=true := by decide +kernel
theorem src5024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5024 := sourceExtend h (src5016 h) ok5016
private def t5024 : Array Src := #[.base (.forbidden [(3,67),(1,144),(2,264)]),.base (.forbidden [(3,67),(2,144),(0,264)]),.base (.forbidden [(3,67),(2,144),(1,264)]),.base (.forbidden [(0,67),(1,144),(2,288)]),.base (.forbidden [(0,67),(1,144),(3,288)]),.base (.forbidden [(0,67),(2,144),(1,288)]),.base (.forbidden [(1,67),(0,144),(2,288)]),.base (.forbidden [(1,67),(0,144),(3,288)])]
private theorem ok5024 : sourceBatch canon pool i pins db 5024 t5024=true := by decide +kernel
theorem src5032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5032 := sourceExtend h (src5024 h) ok5024
private def t5032 : Array Src := #[.base (.forbidden [(1,67),(2,144),(0,288)]),.base (.forbidden [(1,67),(2,144),(3,288)]),.base (.forbidden [(1,67),(3,144),(2,288)]),.base (.forbidden [(2,67),(0,144),(3,288)]),.base (.forbidden [(2,67),(1,144),(0,288)]),.base (.forbidden [(2,67),(1,144),(3,288)]),.base (.forbidden [(2,67),(3,144),(1,288)]),.base (.forbidden [(3,67),(0,144),(1,288)])]
private theorem ok5032 : sourceBatch canon pool i pins db 5032 t5032=true := by decide +kernel
theorem src5040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5040 := sourceExtend h (src5032 h) ok5032
private def t5040 : Array Src := #[.base (.forbidden [(3,67),(1,144),(0,288)]),.base (.forbidden [(3,67),(1,144),(2,288)]),.base (.forbidden [(3,67),(2,144),(0,288)]),.base (.forbidden [(3,67),(2,144),(1,288)]),.base (.forbidden [(0,67),(1,144),(2,516)]),.base (.forbidden [(0,67),(1,144),(3,516)]),.base (.forbidden [(0,67),(2,144),(1,516)]),.base (.forbidden [(0,67),(2,144),(3,516)])]
private theorem ok5040 : sourceBatch canon pool i pins db 5040 t5040=true := by decide +kernel
theorem src5048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5048 := sourceExtend h (src5040 h) ok5040
private def t5048 : Array Src := #[.base (.forbidden [(1,67),(0,144),(2,516)]),.base (.forbidden [(1,67),(0,144),(3,516)]),.base (.forbidden [(1,67),(2,144),(0,516)]),.base (.forbidden [(1,67),(2,144),(3,516)]),.base (.forbidden [(1,67),(3,144),(2,516)]),.base (.forbidden [(2,67),(0,144),(1,516)]),.base (.forbidden [(2,67),(1,144),(0,516)]),.base (.forbidden [(2,67),(1,144),(3,516)])]
private theorem ok5048 : sourceBatch canon pool i pins db 5048 t5048=true := by decide +kernel
theorem src5056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5056 := sourceExtend h (src5048 h) ok5048
end FiveSorted
