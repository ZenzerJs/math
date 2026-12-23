import FiveSortedSrc114

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7360 : Array Src := #[.base (.forbidden [(2,132),(0,320),(3,528)]),.base (.forbidden [(2,132),(1,320),(0,528)]),.base (.forbidden [(2,132),(1,320),(3,528)]),.base (.forbidden [(2,132),(3,320),(0,528)]),.base (.forbidden [(0,136),(1,257),(2,544)]),.base (.forbidden [(0,136),(1,257),(3,544)]),.base (.forbidden [(0,136),(2,257),(1,544)]),.base (.forbidden [(0,136),(2,257),(3,544)])]
private theorem ok7360 : sourceBatch canon pool i pins db 7360 t7360=true := by decide +kernel
theorem src7368 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7368 := sourceExtend h (src7360 h) ok7360
private def t7368 : Array Src := #[.base (.forbidden [(0,136),(3,257),(1,544)]),.base (.forbidden [(0,136),(3,257),(2,544)]),.base (.forbidden [(1,136),(0,257),(2,544)]),.base (.forbidden [(1,136),(0,257),(3,544)]),.base (.forbidden [(1,136),(2,257),(0,544)]),.base (.forbidden [(1,136),(2,257),(3,544)]),.base (.forbidden [(1,136),(3,257),(0,544)]),.base (.forbidden [(1,136),(3,257),(2,544)])]
private theorem ok7368 : sourceBatch canon pool i pins db 7368 t7368=true := by decide +kernel
theorem src7376 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7376 := sourceExtend h (src7368 h) ok7368
private def t7376 : Array Src := #[.base (.forbidden [(2,136),(0,257),(1,544)]),.base (.forbidden [(2,136),(0,257),(3,544)]),.base (.forbidden [(2,136),(1,257),(0,544)]),.base (.forbidden [(2,136),(1,257),(3,544)]),.base (.forbidden [(2,136),(3,257),(0,544)]),.base (.forbidden [(2,136),(3,257),(1,544)]),.base (.forbidden [(3,136),(1,257),(0,544)]),.base (.forbidden [(3,136),(1,257),(2,544)])]
private theorem ok7376 : sourceBatch canon pool i pins db 7376 t7376=true := by decide +kernel
theorem src7384 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7384 := sourceExtend h (src7376 h) ok7376
private def t7384 : Array Src := #[.base (.forbidden [(3,136),(2,257),(0,544)]),.base (.forbidden [(3,136),(2,257),(1,544)]),.base (.forbidden [(0,136),(1,257),(2,576)]),.base (.forbidden [(0,136),(1,257),(3,576)]),.base (.forbidden [(0,136),(2,257),(1,576)]),.base (.forbidden [(0,136),(2,257),(3,576)]),.base (.forbidden [(0,136),(3,257),(1,576)]),.base (.forbidden [(0,136),(3,257),(2,576)])]
private theorem ok7384 : sourceBatch canon pool i pins db 7384 t7384=true := by decide +kernel
theorem src7392 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7392 := sourceExtend h (src7384 h) ok7384
private def t7392 : Array Src := #[.base (.forbidden [(1,136),(0,257),(2,576)]),.base (.forbidden [(1,136),(0,257),(3,576)]),.base (.forbidden [(1,136),(2,257),(0,576)]),.base (.forbidden [(1,136),(2,257),(3,576)]),.base (.forbidden [(1,136),(3,257),(0,576)]),.base (.forbidden [(1,136),(3,257),(2,576)]),.base (.forbidden [(2,136),(0,257),(1,576)]),.base (.forbidden [(2,136),(1,257),(0,576)])]
private theorem ok7392 : sourceBatch canon pool i pins db 7392 t7392=true := by decide +kernel
theorem src7400 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7400 := sourceExtend h (src7392 h) ok7392
private def t7400 : Array Src := #[.base (.forbidden [(2,136),(1,257),(3,576)]),.base (.forbidden [(2,136),(3,257),(0,576)]),.base (.forbidden [(2,136),(3,257),(1,576)]),.base (.forbidden [(3,136),(1,257),(2,576)]),.base (.forbidden [(3,136),(2,257),(0,576)]),.base (.forbidden [(3,136),(2,257),(1,576)]),.base (.forbidden [(0,136),(1,258),(2,516)]),.base (.forbidden [(0,136),(1,258),(3,516)])]
private theorem ok7400 : sourceBatch canon pool i pins db 7400 t7400=true := by decide +kernel
theorem src7408 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7408 := sourceExtend h (src7400 h) ok7400
private def t7408 : Array Src := #[.base (.forbidden [(0,136),(2,258),(1,516)]),.base (.forbidden [(0,136),(2,258),(3,516)]),.base (.forbidden [(0,136),(3,258),(1,516)]),.base (.forbidden [(0,136),(3,258),(2,516)]),.base (.forbidden [(1,136),(0,258),(2,516)]),.base (.forbidden [(1,136),(0,258),(3,516)]),.base (.forbidden [(1,136),(2,258),(0,516)]),.base (.forbidden [(1,136),(2,258),(3,516)])]
private theorem ok7408 : sourceBatch canon pool i pins db 7408 t7408=true := by decide +kernel
theorem src7416 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7416 := sourceExtend h (src7408 h) ok7408
private def t7416 : Array Src := #[.base (.forbidden [(1,136),(3,258),(0,516)]),.base (.forbidden [(1,136),(3,258),(2,516)]),.base (.forbidden [(2,136),(0,258),(1,516)]),.base (.forbidden [(2,136),(0,258),(3,516)]),.base (.forbidden [(2,136),(1,258),(0,516)]),.base (.forbidden [(2,136),(1,258),(3,516)]),.base (.forbidden [(2,136),(3,258),(0,516)]),.base (.forbidden [(2,136),(3,258),(1,516)])]
private theorem ok7416 : sourceBatch canon pool i pins db 7416 t7416=true := by decide +kernel
theorem src7424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7424 := sourceExtend h (src7416 h) ok7416
end FiveSorted
