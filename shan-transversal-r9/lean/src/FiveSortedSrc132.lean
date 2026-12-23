import FiveSortedSrc131

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8448 : Array Src := #[.base (.forbidden [(2,160),(3,320),(1,528)]),.base (.forbidden [(3,160),(0,320),(1,528)]),.base (.forbidden [(3,160),(0,320),(2,528)]),.base (.forbidden [(3,160),(1,320),(0,528)]),.base (.forbidden [(3,160),(1,320),(2,528)]),.base (.forbidden [(3,160),(2,320),(0,528)]),.base (.forbidden [(3,160),(2,320),(1,528)]),.base (.forbidden [(1,192),(0,257),(2,516)])]
private theorem ok8448 : sourceBatch canon pool i pins db 8448 t8448=true := by decide +kernel
theorem src8456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8456 := sourceExtend h (src8448 h) ok8448
private def t8456 : Array Src := #[.base (.forbidden [(1,192),(3,257),(0,516)]),.base (.forbidden [(1,192),(3,257),(2,516)]),.base (.forbidden [(2,192),(0,257),(1,516)]),.base (.forbidden [(2,192),(0,257),(3,516)]),.base (.forbidden [(2,192),(1,257),(0,516)]),.base (.forbidden [(2,192),(1,257),(3,516)]),.base (.forbidden [(2,192),(3,257),(0,516)]),.base (.forbidden [(2,192),(3,257),(1,516)])]
private theorem ok8456 : sourceBatch canon pool i pins db 8456 t8456=true := by decide +kernel
theorem src8464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8464 := sourceExtend h (src8456 h) ok8456
private def t8464 : Array Src := #[.base (.forbidden [(3,192),(0,257),(1,516)]),.base (.forbidden [(3,192),(0,257),(2,516)]),.base (.forbidden [(3,192),(1,257),(0,516)]),.base (.forbidden [(3,192),(1,257),(2,516)]),.base (.forbidden [(3,192),(2,257),(0,516)]),.base (.forbidden [(3,192),(2,257),(1,516)]),.base (.forbidden [(1,192),(0,257),(2,520)]),.base (.forbidden [(1,192),(2,257),(3,520)])]
private theorem ok8464 : sourceBatch canon pool i pins db 8464 t8464=true := by decide +kernel
theorem src8472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8472 := sourceExtend h (src8464 h) ok8464
private def t8472 : Array Src := #[.base (.forbidden [(1,192),(3,257),(0,520)]),.base (.forbidden [(1,192),(3,257),(2,520)]),.base (.forbidden [(2,192),(0,257),(1,520)]),.base (.forbidden [(2,192),(0,257),(3,520)]),.base (.forbidden [(2,192),(1,257),(0,520)]),.base (.forbidden [(2,192),(1,257),(3,520)]),.base (.forbidden [(2,192),(3,257),(0,520)]),.base (.forbidden [(2,192),(3,257),(1,520)])]
private theorem ok8472 : sourceBatch canon pool i pins db 8472 t8472=true := by decide +kernel
theorem src8480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8480 := sourceExtend h (src8472 h) ok8472
private def t8480 : Array Src := #[.base (.forbidden [(3,192),(0,257),(1,520)]),.base (.forbidden [(3,192),(0,257),(2,520)]),.base (.forbidden [(3,192),(1,257),(0,520)]),.base (.forbidden [(3,192),(1,257),(2,520)]),.base (.forbidden [(3,192),(2,257),(0,520)]),.base (.forbidden [(3,192),(2,257),(1,520)]),.base (.forbidden [(0,192),(3,257),(2,528)]),.base (.forbidden [(1,192),(0,257),(2,528)])]
private theorem ok8480 : sourceBatch canon pool i pins db 8480 t8480=true := by decide +kernel
theorem src8488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8488 := sourceExtend h (src8480 h) ok8480
private def t8488 : Array Src := #[.base (.forbidden [(1,192),(3,257),(0,528)]),.base (.forbidden [(1,192),(3,257),(2,528)]),.base (.forbidden [(2,192),(0,257),(1,528)]),.base (.forbidden [(2,192),(0,257),(3,528)]),.base (.forbidden [(2,192),(1,257),(0,528)]),.base (.forbidden [(2,192),(1,257),(3,528)]),.base (.forbidden [(2,192),(3,257),(0,528)]),.base (.forbidden [(2,192),(3,257),(1,528)])]
private theorem ok8488 : sourceBatch canon pool i pins db 8488 t8488=true := by decide +kernel
theorem src8496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8496 := sourceExtend h (src8488 h) ok8488
private def t8496 : Array Src := #[.base (.forbidden [(3,192),(0,257),(1,528)]),.base (.forbidden [(3,192),(0,257),(2,528)]),.base (.forbidden [(3,192),(1,257),(0,528)]),.base (.forbidden [(3,192),(1,257),(2,528)]),.base (.forbidden [(3,192),(2,257),(0,528)]),.base (.forbidden [(3,192),(2,257),(1,528)]),.base (.forbidden [(1,192),(0,257),(2,544)]),.base (.forbidden [(1,192),(3,257),(0,544)])]
private theorem ok8496 : sourceBatch canon pool i pins db 8496 t8496=true := by decide +kernel
theorem src8504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8504 := sourceExtend h (src8496 h) ok8496
private def t8504 : Array Src := #[.base (.forbidden [(1,192),(3,257),(2,544)]),.base (.forbidden [(2,192),(0,257),(1,544)]),.base (.forbidden [(2,192),(0,257),(3,544)]),.base (.forbidden [(2,192),(1,257),(0,544)]),.base (.forbidden [(2,192),(1,257),(3,544)]),.base (.forbidden [(2,192),(3,257),(0,544)]),.base (.forbidden [(2,192),(3,257),(1,544)]),.base (.forbidden [(3,192),(0,257),(1,544)])]
private theorem ok8504 : sourceBatch canon pool i pins db 8504 t8504=true := by decide +kernel
theorem src8512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8512 := sourceExtend h (src8504 h) ok8504
end FiveSorted
