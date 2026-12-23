import FiveSortedSrc78

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5056 : Array Src := #[.base (.forbidden [(2,67),(3,144),(0,516)]),.base (.forbidden [(2,67),(3,144),(1,516)]),.base (.forbidden [(3,67),(0,144),(1,516)]),.base (.forbidden [(3,67),(0,144),(2,516)]),.base (.forbidden [(3,67),(1,144),(0,516)]),.base (.forbidden [(3,67),(1,144),(2,516)]),.base (.forbidden [(3,67),(2,144),(0,516)]),.base (.forbidden [(3,67),(2,144),(1,516)])]
private theorem ok5056 : sourceBatch canon pool i pins db 5056 t5056=true := by decide +kernel
theorem src5064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5064 := sourceExtend h (src5056 h) ok5056
private def t5064 : Array Src := #[.base (.forbidden [(0,67),(1,144),(2,520)]),.base (.forbidden [(0,67),(1,144),(3,520)]),.base (.forbidden [(0,67),(2,144),(3,520)]),.base (.forbidden [(0,67),(3,144),(2,520)]),.base (.forbidden [(1,67),(0,144),(2,520)]),.base (.forbidden [(1,67),(0,144),(3,520)]),.base (.forbidden [(1,67),(2,144),(0,520)]),.base (.forbidden [(1,67),(2,144),(3,520)])]
private theorem ok5064 : sourceBatch canon pool i pins db 5064 t5064=true := by decide +kernel
theorem src5072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5072 := sourceExtend h (src5064 h) ok5064
private def t5072 : Array Src := #[.base (.forbidden [(1,67),(3,144),(0,520)]),.base (.forbidden [(2,67),(0,144),(1,520)]),.base (.forbidden [(2,67),(1,144),(0,520)]),.base (.forbidden [(2,67),(1,144),(3,520)]),.base (.forbidden [(2,67),(3,144),(0,520)]),.base (.forbidden [(2,67),(3,144),(1,520)]),.base (.forbidden [(3,67),(0,144),(1,520)]),.base (.forbidden [(3,67),(0,144),(2,520)])]
private theorem ok5072 : sourceBatch canon pool i pins db 5072 t5072=true := by decide +kernel
theorem src5080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5080 := sourceExtend h (src5072 h) ok5072
private def t5080 : Array Src := #[.base (.forbidden [(3,67),(1,144),(0,520)]),.base (.forbidden [(3,67),(1,144),(2,520)]),.base (.forbidden [(3,67),(2,144),(0,520)]),.base (.forbidden [(3,67),(2,144),(1,520)]),.base (.forbidden [(0,67),(1,144),(2,544)]),.base (.forbidden [(0,67),(1,144),(3,544)]),.base (.forbidden [(0,67),(2,144),(1,544)]),.base (.forbidden [(0,67),(2,144),(3,544)])]
private theorem ok5080 : sourceBatch canon pool i pins db 5080 t5080=true := by decide +kernel
theorem src5088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5088 := sourceExtend h (src5080 h) ok5080
private def t5088 : Array Src := #[.base (.forbidden [(1,67),(0,144),(2,544)]),.base (.forbidden [(1,67),(0,144),(3,544)]),.base (.forbidden [(1,67),(2,144),(0,544)]),.base (.forbidden [(1,67),(2,144),(3,544)]),.base (.forbidden [(2,67),(0,144),(1,544)]),.base (.forbidden [(2,67),(1,144),(0,544)]),.base (.forbidden [(2,67),(1,144),(3,544)]),.base (.forbidden [(2,67),(3,144),(0,544)])]
private theorem ok5088 : sourceBatch canon pool i pins db 5088 t5088=true := by decide +kernel
theorem src5096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5096 := sourceExtend h (src5088 h) ok5088
private def t5096 : Array Src := #[.base (.forbidden [(2,67),(3,144),(1,544)]),.base (.forbidden [(3,67),(0,144),(2,544)]),.base (.forbidden [(3,67),(1,144),(0,544)]),.base (.forbidden [(3,67),(1,144),(2,544)]),.base (.forbidden [(3,67),(2,144),(0,544)]),.base (.forbidden [(3,67),(2,144),(1,544)]),.base (.forbidden [(0,67),(1,144),(2,768)]),.base (.forbidden [(0,67),(2,144),(1,768)])]
private theorem ok5096 : sourceBatch canon pool i pins db 5096 t5096=true := by decide +kernel
theorem src5104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5104 := sourceExtend h (src5096 h) ok5096
private def t5104 : Array Src := #[.base (.forbidden [(0,67),(2,144),(3,768)]),.base (.forbidden [(1,67),(0,144),(2,768)]),.base (.forbidden [(1,67),(2,144),(0,768)]),.base (.forbidden [(1,67),(2,144),(3,768)]),.base (.forbidden [(1,67),(3,144),(2,768)]),.base (.forbidden [(2,67),(0,144),(1,768)]),.base (.forbidden [(2,67),(1,144),(0,768)]),.base (.forbidden [(2,67),(1,144),(3,768)])]
private theorem ok5104 : sourceBatch canon pool i pins db 5104 t5104=true := by decide +kernel
theorem src5112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5112 := sourceExtend h (src5104 h) ok5104
private def t5112 : Array Src := #[.base (.forbidden [(2,67),(3,144),(0,768)]),.base (.forbidden [(2,67),(3,144),(1,768)]),.base (.forbidden [(3,67),(0,144),(1,768)]),.base (.forbidden [(3,67),(1,144),(0,768)]),.base (.forbidden [(3,67),(1,144),(2,768)]),.base (.forbidden [(3,67),(2,144),(0,768)]),.base (.forbidden [(3,67),(2,144),(1,768)]),.base (.forbidden [(0,67),(1,160),(2,260)])]
private theorem ok5112 : sourceBatch canon pool i pins db 5112 t5112=true := by decide +kernel
theorem src5120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5120 := sourceExtend h (src5112 h) ok5112
end FiveSorted
