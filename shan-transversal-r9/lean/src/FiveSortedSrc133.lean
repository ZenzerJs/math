import FiveSortedSrc132

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t8512 : Array Src := #[.base (.forbidden [(3,192),(0,257),(2,544)]),.base (.forbidden [(3,192),(1,257),(0,544)]),.base (.forbidden [(3,192),(1,257),(2,544)]),.base (.forbidden [(3,192),(2,257),(0,544)]),.base (.forbidden [(3,192),(2,257),(1,544)]),.base (.forbidden [(1,192),(0,258),(2,516)]),.base (.forbidden [(1,192),(3,258),(0,516)]),.base (.forbidden [(1,192),(3,258),(2,516)])]
private theorem ok8512 : sourceBatch canon pool i pins db 8512 t8512=true := by decide +kernel
theorem src8520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8520 := sourceExtend h (src8512 h) ok8512
private def t8520 : Array Src := #[.base (.forbidden [(2,192),(0,258),(1,516)]),.base (.forbidden [(2,192),(0,258),(3,516)]),.base (.forbidden [(2,192),(1,258),(0,516)]),.base (.forbidden [(2,192),(1,258),(3,516)]),.base (.forbidden [(2,192),(3,258),(0,516)]),.base (.forbidden [(2,192),(3,258),(1,516)]),.base (.forbidden [(3,192),(0,258),(1,516)]),.base (.forbidden [(3,192),(0,258),(2,516)])]
private theorem ok8520 : sourceBatch canon pool i pins db 8520 t8520=true := by decide +kernel
theorem src8528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8528 := sourceExtend h (src8520 h) ok8520
private def t8528 : Array Src := #[.base (.forbidden [(3,192),(1,258),(0,516)]),.base (.forbidden [(3,192),(1,258),(2,516)]),.base (.forbidden [(3,192),(2,258),(0,516)]),.base (.forbidden [(3,192),(2,258),(1,516)]),.base (.forbidden [(1,192),(0,258),(2,520)]),.base (.forbidden [(1,192),(2,258),(3,520)]),.base (.forbidden [(1,192),(3,258),(0,520)]),.base (.forbidden [(1,192),(3,258),(2,520)])]
private theorem ok8528 : sourceBatch canon pool i pins db 8528 t8528=true := by decide +kernel
theorem src8536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8536 := sourceExtend h (src8528 h) ok8528
private def t8536 : Array Src := #[.base (.forbidden [(2,192),(0,258),(1,520)]),.base (.forbidden [(2,192),(0,258),(3,520)]),.base (.forbidden [(2,192),(1,258),(0,520)]),.base (.forbidden [(2,192),(1,258),(3,520)]),.base (.forbidden [(2,192),(3,258),(0,520)]),.base (.forbidden [(2,192),(3,258),(1,520)]),.base (.forbidden [(3,192),(0,258),(1,520)]),.base (.forbidden [(3,192),(0,258),(2,520)])]
private theorem ok8536 : sourceBatch canon pool i pins db 8536 t8536=true := by decide +kernel
theorem src8544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8544 := sourceExtend h (src8536 h) ok8536
private def t8544 : Array Src := #[.base (.forbidden [(3,192),(1,258),(0,520)]),.base (.forbidden [(3,192),(1,258),(2,520)]),.base (.forbidden [(3,192),(2,258),(0,520)]),.base (.forbidden [(3,192),(2,258),(1,520)]),.base (.forbidden [(1,192),(0,258),(2,528)]),.base (.forbidden [(1,192),(3,258),(0,528)]),.base (.forbidden [(1,192),(3,258),(2,528)]),.base (.forbidden [(2,192),(0,258),(1,528)])]
private theorem ok8544 : sourceBatch canon pool i pins db 8544 t8544=true := by decide +kernel
theorem src8552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8552 := sourceExtend h (src8544 h) ok8544
private def t8552 : Array Src := #[.base (.forbidden [(2,192),(0,258),(3,528)]),.base (.forbidden [(2,192),(1,258),(0,528)]),.base (.forbidden [(2,192),(1,258),(3,528)]),.base (.forbidden [(2,192),(3,258),(0,528)]),.base (.forbidden [(2,192),(3,258),(1,528)]),.base (.forbidden [(3,192),(0,258),(1,528)]),.base (.forbidden [(3,192),(0,258),(2,528)]),.base (.forbidden [(3,192),(1,258),(0,528)])]
private theorem ok8552 : sourceBatch canon pool i pins db 8552 t8552=true := by decide +kernel
theorem src8560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8560 := sourceExtend h (src8552 h) ok8552
private def t8560 : Array Src := #[.base (.forbidden [(3,192),(1,258),(2,528)]),.base (.forbidden [(3,192),(2,258),(0,528)]),.base (.forbidden [(3,192),(2,258),(1,528)]),.base (.forbidden [(1,192),(0,258),(2,544)]),.base (.forbidden [(1,192),(3,258),(0,544)]),.base (.forbidden [(1,192),(3,258),(2,544)]),.base (.forbidden [(2,192),(0,258),(1,544)]),.base (.forbidden [(2,192),(0,258),(3,544)])]
private theorem ok8560 : sourceBatch canon pool i pins db 8560 t8560=true := by decide +kernel
theorem src8568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8568 := sourceExtend h (src8560 h) ok8560
private def t8568 : Array Src := #[.base (.forbidden [(2,192),(1,258),(0,544)]),.base (.forbidden [(2,192),(1,258),(3,544)]),.base (.forbidden [(2,192),(3,258),(0,544)]),.base (.forbidden [(2,192),(3,258),(1,544)]),.base (.forbidden [(3,192),(0,258),(1,544)]),.base (.forbidden [(3,192),(0,258),(2,544)]),.base (.forbidden [(3,192),(1,258),(0,544)]),.base (.forbidden [(3,192),(1,258),(2,544)])]
private theorem ok8568 : sourceBatch canon pool i pins db 8568 t8568=true := by decide +kernel
theorem src8576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 8576 := sourceExtend h (src8568 h) ok8568
end FiveSorted
