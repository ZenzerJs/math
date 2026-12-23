import FiveSortedSrc135

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8704 : Array Src := #[.base (.forbidden [(2,192),(1,272),(3,513)]),.base (.forbidden [(2,192),(3,272),(0,513)]),.base (.forbidden [(2,192),(3,272),(1,513)]),.base (.forbidden [(3,192),(0,272),(1,513)]),.base (.forbidden [(3,192),(0,272),(2,513)]),.base (.forbidden [(3,192),(1,272),(0,513)]),.base (.forbidden [(3,192),(1,272),(2,513)]),.base (.forbidden [(3,192),(2,272),(0,513)])]
private theorem ok8704 : sourceBatch canon pool i pins db 8704 t8704=true := by decide +kernel
theorem src8712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8712 := sourceExtend h (src8704 h) ok8704
private def t8712 : Array Src := #[.base (.forbidden [(3,192),(2,272),(1,513)]),.base (.forbidden [(1,192),(0,272),(2,514)]),.base (.forbidden [(1,192),(3,272),(0,514)]),.base (.forbidden [(1,192),(3,272),(2,514)]),.base (.forbidden [(2,192),(0,272),(1,514)]),.base (.forbidden [(2,192),(0,272),(3,514)]),.base (.forbidden [(2,192),(1,272),(0,514)]),.base (.forbidden [(2,192),(1,272),(3,514)])]
private theorem ok8712 : sourceBatch canon pool i pins db 8712 t8712=true := by decide +kernel
theorem src8720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8720 := sourceExtend h (src8712 h) ok8712
private def t8720 : Array Src := #[.base (.forbidden [(2,192),(3,272),(0,514)]),.base (.forbidden [(2,192),(3,272),(1,514)]),.base (.forbidden [(3,192),(0,272),(1,514)]),.base (.forbidden [(3,192),(0,272),(2,514)]),.base (.forbidden [(3,192),(1,272),(0,514)]),.base (.forbidden [(3,192),(1,272),(2,514)]),.base (.forbidden [(3,192),(2,272),(0,514)]),.base (.forbidden [(3,192),(2,272),(1,514)])]
private theorem ok8720 : sourceBatch canon pool i pins db 8720 t8720=true := by decide +kernel
theorem src8728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8728 := sourceExtend h (src8720 h) ok8720
private def t8728 : Array Src := #[.base (.forbidden [(1,192),(0,272),(2,516)]),.base (.forbidden [(1,192),(3,272),(0,516)]),.base (.forbidden [(1,192),(3,272),(2,516)]),.base (.forbidden [(2,192),(0,272),(1,516)]),.base (.forbidden [(2,192),(0,272),(3,516)]),.base (.forbidden [(2,192),(1,272),(0,516)]),.base (.forbidden [(2,192),(1,272),(3,516)]),.base (.forbidden [(2,192),(3,272),(0,516)])]
private theorem ok8728 : sourceBatch canon pool i pins db 8728 t8728=true := by decide +kernel
theorem src8736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8736 := sourceExtend h (src8728 h) ok8728
private def t8736 : Array Src := #[.base (.forbidden [(2,192),(3,272),(1,516)]),.base (.forbidden [(3,192),(0,272),(1,516)]),.base (.forbidden [(3,192),(0,272),(2,516)]),.base (.forbidden [(3,192),(1,272),(0,516)]),.base (.forbidden [(3,192),(1,272),(2,516)]),.base (.forbidden [(3,192),(2,272),(0,516)]),.base (.forbidden [(3,192),(2,272),(1,516)]),.base (.forbidden [(1,192),(0,272),(2,544)])]
private theorem ok8736 : sourceBatch canon pool i pins db 8736 t8736=true := by decide +kernel
theorem src8744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8744 := sourceExtend h (src8736 h) ok8736
private def t8744 : Array Src := #[.base (.forbidden [(1,192),(3,272),(0,544)]),.base (.forbidden [(1,192),(3,272),(2,544)]),.base (.forbidden [(2,192),(0,272),(1,544)]),.base (.forbidden [(2,192),(0,272),(3,544)]),.base (.forbidden [(2,192),(1,272),(0,544)]),.base (.forbidden [(2,192),(1,272),(3,544)]),.base (.forbidden [(2,192),(3,272),(0,544)]),.base (.forbidden [(2,192),(3,272),(1,544)])]
private theorem ok8744 : sourceBatch canon pool i pins db 8744 t8744=true := by decide +kernel
theorem src8752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8752 := sourceExtend h (src8744 h) ok8744
private def t8752 : Array Src := #[.base (.forbidden [(3,192),(0,272),(1,544)]),.base (.forbidden [(3,192),(0,272),(2,544)]),.base (.forbidden [(3,192),(1,272),(0,544)]),.base (.forbidden [(3,192),(1,272),(2,544)]),.base (.forbidden [(3,192),(2,272),(0,544)]),.base (.forbidden [(3,192),(2,272),(1,544)]),.base (.forbidden [(1,192),(0,288),(2,513)]),.base (.forbidden [(1,192),(3,288),(0,513)])]
private theorem ok8752 : sourceBatch canon pool i pins db 8752 t8752=true := by decide +kernel
theorem src8760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8760 := sourceExtend h (src8752 h) ok8752
private def t8760 : Array Src := #[.base (.forbidden [(1,192),(3,288),(2,513)]),.base (.forbidden [(2,192),(0,288),(1,513)]),.base (.forbidden [(2,192),(0,288),(3,513)]),.base (.forbidden [(2,192),(1,288),(0,513)]),.base (.forbidden [(2,192),(1,288),(3,513)]),.base (.forbidden [(2,192),(3,288),(0,513)]),.base (.forbidden [(2,192),(3,288),(1,513)]),.base (.forbidden [(3,192),(0,288),(1,513)])]
private theorem ok8760 : sourceBatch canon pool i pins db 8760 t8760=true := by decide +kernel
theorem src8768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8768 := sourceExtend h (src8760 h) ok8760
end FiveSorted
