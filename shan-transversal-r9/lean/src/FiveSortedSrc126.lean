import FiveSortedSrc125

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8064 : Array Src := #[.base (.forbidden [(0,144),(1,320),(3,516)]),.base (.forbidden [(0,144),(3,320),(1,516)]),.base (.forbidden [(0,144),(3,320),(2,516)]),.base (.forbidden [(1,144),(0,320),(2,516)]),.base (.forbidden [(1,144),(0,320),(3,516)]),.base (.forbidden [(1,144),(2,320),(0,516)]),.base (.forbidden [(1,144),(2,320),(3,516)]),.base (.forbidden [(1,144),(3,320),(0,516)])]
private theorem ok8064 : sourceBatch canon pool i pins db 8064 t8064=true := by decide +kernel
theorem src8072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8072 := sourceExtend h (src8064 h) ok8064
private def t8072 : Array Src := #[.base (.forbidden [(1,144),(3,320),(2,516)]),.base (.forbidden [(2,144),(0,320),(1,516)]),.base (.forbidden [(2,144),(0,320),(3,516)]),.base (.forbidden [(2,144),(1,320),(0,516)]),.base (.forbidden [(2,144),(1,320),(3,516)]),.base (.forbidden [(2,144),(3,320),(0,516)]),.base (.forbidden [(2,144),(3,320),(1,516)]),.base (.forbidden [(3,144),(0,320),(2,516)])]
private theorem ok8072 : sourceBatch canon pool i pins db 8072 t8072=true := by decide +kernel
theorem src8080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8080 := sourceExtend h (src8072 h) ok8072
private def t8080 : Array Src := #[.base (.forbidden [(3,144),(1,320),(0,516)]),.base (.forbidden [(3,144),(2,320),(0,516)]),.base (.forbidden [(0,144),(1,320),(2,544)]),.base (.forbidden [(0,144),(1,320),(3,544)]),.base (.forbidden [(0,144),(2,320),(1,544)]),.base (.forbidden [(0,144),(3,320),(1,544)]),.base (.forbidden [(0,144),(3,320),(2,544)]),.base (.forbidden [(1,144),(0,320),(2,544)])]
private theorem ok8080 : sourceBatch canon pool i pins db 8080 t8080=true := by decide +kernel
theorem src8088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8088 := sourceExtend h (src8080 h) ok8080
private def t8088 : Array Src := #[.base (.forbidden [(1,144),(0,320),(3,544)]),.base (.forbidden [(1,144),(2,320),(0,544)]),.base (.forbidden [(1,144),(2,320),(3,544)]),.base (.forbidden [(1,144),(3,320),(0,544)]),.base (.forbidden [(1,144),(3,320),(2,544)]),.base (.forbidden [(2,144),(0,320),(1,544)]),.base (.forbidden [(2,144),(0,320),(3,544)]),.base (.forbidden [(2,144),(1,320),(0,544)])]
private theorem ok8088 : sourceBatch canon pool i pins db 8088 t8088=true := by decide +kernel
theorem src8096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8096 := sourceExtend h (src8088 h) ok8088
private def t8096 : Array Src := #[.base (.forbidden [(2,144),(1,320),(3,544)]),.base (.forbidden [(2,144),(3,320),(0,544)]),.base (.forbidden [(2,144),(3,320),(1,544)]),.base (.forbidden [(3,144),(0,320),(2,544)]),.base (.forbidden [(3,144),(1,320),(0,544)]),.base (.forbidden [(3,144),(1,320),(2,544)]),.base (.forbidden [(3,144),(2,320),(0,544)]),.base (.forbidden [(3,144),(2,320),(1,544)])]
private theorem ok8096 : sourceBatch canon pool i pins db 8096 t8096=true := by decide +kernel
theorem src8104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8104 := sourceExtend h (src8096 h) ok8096
private def t8104 : Array Src := #[.base (.forbidden [(0,160),(1,257),(2,520)]),.base (.forbidden [(0,160),(3,257),(1,520)]),.base (.forbidden [(0,160),(3,257),(2,520)]),.base (.forbidden [(1,160),(0,257),(2,520)]),.base (.forbidden [(1,160),(0,257),(3,520)]),.base (.forbidden [(1,160),(2,257),(0,520)]),.base (.forbidden [(1,160),(2,257),(3,520)]),.base (.forbidden [(1,160),(3,257),(0,520)])]
private theorem ok8104 : sourceBatch canon pool i pins db 8104 t8104=true := by decide +kernel
theorem src8112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8112 := sourceExtend h (src8104 h) ok8104
private def t8112 : Array Src := #[.base (.forbidden [(1,160),(3,257),(2,520)]),.base (.forbidden [(2,160),(0,257),(1,520)]),.base (.forbidden [(2,160),(0,257),(3,520)]),.base (.forbidden [(2,160),(1,257),(0,520)]),.base (.forbidden [(2,160),(1,257),(3,520)]),.base (.forbidden [(2,160),(3,257),(0,520)]),.base (.forbidden [(2,160),(3,257),(1,520)]),.base (.forbidden [(3,160),(0,257),(1,520)])]
private theorem ok8112 : sourceBatch canon pool i pins db 8112 t8112=true := by decide +kernel
theorem src8120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8120 := sourceExtend h (src8112 h) ok8112
private def t8120 : Array Src := #[.base (.forbidden [(3,160),(0,257),(2,520)]),.base (.forbidden [(3,160),(1,257),(0,520)]),.base (.forbidden [(3,160),(1,257),(2,520)]),.base (.forbidden [(3,160),(2,257),(0,520)]),.base (.forbidden [(3,160),(2,257),(1,520)]),.base (.forbidden [(0,160),(1,257),(2,576)]),.base (.forbidden [(0,160),(2,257),(3,576)]),.base (.forbidden [(0,160),(3,257),(2,576)])]
private theorem ok8120 : sourceBatch canon pool i pins db 8120 t8120=true := by decide +kernel
theorem src8128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8128 := sourceExtend h (src8120 h) ok8120
end FiveSorted
