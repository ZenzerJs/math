import FiveSortedSrc120

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7744 : Array Src := #[.base (.forbidden [(2,144),(3,257),(0,516)]),.base (.forbidden [(2,144),(3,257),(1,516)]),.base (.forbidden [(3,144),(0,257),(2,516)]),.base (.forbidden [(3,144),(1,257),(0,516)]),.base (.forbidden [(3,144),(1,257),(2,516)]),.base (.forbidden [(3,144),(2,257),(0,516)]),.base (.forbidden [(0,144),(1,257),(2,576)]),.base (.forbidden [(0,144),(1,257),(3,576)])]
private theorem ok7744 : sourceBatch canon pool i pins db 7744 t7744=true := by decide +kernel
theorem src7752 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7752 := sourceExtend h (src7744 h) ok7744
private def t7752 : Array Src := #[.base (.forbidden [(0,144),(2,257),(1,576)]),.base (.forbidden [(0,144),(2,257),(3,576)]),.base (.forbidden [(0,144),(3,257),(1,576)]),.base (.forbidden [(0,144),(3,257),(2,576)]),.base (.forbidden [(1,144),(0,257),(2,576)]),.base (.forbidden [(1,144),(0,257),(3,576)]),.base (.forbidden [(1,144),(2,257),(0,576)]),.base (.forbidden [(1,144),(2,257),(3,576)])]
private theorem ok7752 : sourceBatch canon pool i pins db 7752 t7752=true := by decide +kernel
theorem src7760 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7760 := sourceExtend h (src7752 h) ok7752
private def t7760 : Array Src := #[.base (.forbidden [(1,144),(3,257),(0,576)]),.base (.forbidden [(1,144),(3,257),(2,576)]),.base (.forbidden [(2,144),(0,257),(1,576)]),.base (.forbidden [(2,144),(0,257),(3,576)]),.base (.forbidden [(2,144),(1,257),(0,576)]),.base (.forbidden [(2,144),(1,257),(3,576)]),.base (.forbidden [(2,144),(3,257),(0,576)]),.base (.forbidden [(2,144),(3,257),(1,576)])]
private theorem ok7760 : sourceBatch canon pool i pins db 7760 t7760=true := by decide +kernel
theorem src7768 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7768 := sourceExtend h (src7760 h) ok7760
private def t7768 : Array Src := #[.base (.forbidden [(3,144),(0,257),(2,576)]),.base (.forbidden [(3,144),(1,257),(2,576)]),.base (.forbidden [(3,144),(2,257),(0,576)]),.base (.forbidden [(3,144),(2,257),(1,576)]),.base (.forbidden [(0,144),(1,258),(2,544)]),.base (.forbidden [(0,144),(3,258),(1,544)]),.base (.forbidden [(0,144),(3,258),(2,544)]),.base (.forbidden [(1,144),(0,258),(2,544)])]
private theorem ok7768 : sourceBatch canon pool i pins db 7768 t7768=true := by decide +kernel
theorem src7776 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7776 := sourceExtend h (src7768 h) ok7768
private def t7776 : Array Src := #[.base (.forbidden [(1,144),(0,258),(3,544)]),.base (.forbidden [(1,144),(2,258),(0,544)]),.base (.forbidden [(1,144),(2,258),(3,544)]),.base (.forbidden [(1,144),(3,258),(0,544)]),.base (.forbidden [(1,144),(3,258),(2,544)]),.base (.forbidden [(2,144),(0,258),(1,544)]),.base (.forbidden [(2,144),(0,258),(3,544)]),.base (.forbidden [(2,144),(1,258),(0,544)])]
private theorem ok7776 : sourceBatch canon pool i pins db 7776 t7776=true := by decide +kernel
theorem src7784 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7784 := sourceExtend h (src7776 h) ok7776
private def t7784 : Array Src := #[.base (.forbidden [(2,144),(1,258),(3,544)]),.base (.forbidden [(2,144),(3,258),(0,544)]),.base (.forbidden [(2,144),(3,258),(1,544)]),.base (.forbidden [(3,144),(0,258),(1,544)]),.base (.forbidden [(3,144),(1,258),(0,544)]),.base (.forbidden [(3,144),(1,258),(2,544)]),.base (.forbidden [(3,144),(2,258),(0,544)]),.base (.forbidden [(3,144),(2,258),(1,544)])]
private theorem ok7784 : sourceBatch canon pool i pins db 7784 t7784=true := by decide +kernel
theorem src7792 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7792 := sourceExtend h (src7784 h) ok7784
private def t7792 : Array Src := #[.base (.forbidden [(0,144),(1,258),(2,576)]),.base (.forbidden [(0,144),(1,258),(3,576)]),.base (.forbidden [(0,144),(2,258),(1,576)]),.base (.forbidden [(0,144),(2,258),(3,576)]),.base (.forbidden [(0,144),(3,258),(1,576)]),.base (.forbidden [(0,144),(3,258),(2,576)]),.base (.forbidden [(1,144),(0,258),(2,576)]),.base (.forbidden [(1,144),(0,258),(3,576)])]
private theorem ok7792 : sourceBatch canon pool i pins db 7792 t7792=true := by decide +kernel
theorem src7800 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7800 := sourceExtend h (src7792 h) ok7792
private def t7800 : Array Src := #[.base (.forbidden [(1,144),(2,258),(0,576)]),.base (.forbidden [(1,144),(2,258),(3,576)]),.base (.forbidden [(1,144),(3,258),(0,576)]),.base (.forbidden [(1,144),(3,258),(2,576)]),.base (.forbidden [(2,144),(0,258),(1,576)]),.base (.forbidden [(2,144),(0,258),(3,576)]),.base (.forbidden [(2,144),(1,258),(0,576)]),.base (.forbidden [(2,144),(1,258),(3,576)])]
private theorem ok7800 : sourceBatch canon pool i pins db 7800 t7800=true := by decide +kernel
theorem src7808 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7808 := sourceExtend h (src7800 h) ok7800
end FiveSorted
