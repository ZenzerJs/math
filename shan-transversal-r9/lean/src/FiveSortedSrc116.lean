import FiveSortedSrc115

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7424 : Array Src := #[.base (.forbidden [(3,136),(0,258),(1,516)]),.base (.forbidden [(3,136),(0,258),(2,516)]),.base (.forbidden [(3,136),(2,258),(0,516)]),.base (.forbidden [(0,136),(1,258),(2,576)]),.base (.forbidden [(0,136),(1,258),(3,576)]),.base (.forbidden [(0,136),(2,258),(1,576)]),.base (.forbidden [(0,136),(2,258),(3,576)]),.base (.forbidden [(0,136),(3,258),(1,576)])]
private theorem ok7424 : sourceBatch canon pool i pins db 7424 t7424=true := by decide +kernel
theorem src7432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7432 := sourceExtend h (src7424 h) ok7424
private def t7432 : Array Src := #[.base (.forbidden [(0,136),(3,258),(2,576)]),.base (.forbidden [(1,136),(0,258),(2,576)]),.base (.forbidden [(1,136),(0,258),(3,576)]),.base (.forbidden [(1,136),(2,258),(0,576)]),.base (.forbidden [(1,136),(2,258),(3,576)]),.base (.forbidden [(1,136),(3,258),(0,576)]),.base (.forbidden [(1,136),(3,258),(2,576)]),.base (.forbidden [(2,136),(0,258),(1,576)])]
private theorem ok7432 : sourceBatch canon pool i pins db 7432 t7432=true := by decide +kernel
theorem src7440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7440 := sourceExtend h (src7432 h) ok7432
private def t7440 : Array Src := #[.base (.forbidden [(2,136),(0,258),(3,576)]),.base (.forbidden [(2,136),(1,258),(0,576)]),.base (.forbidden [(2,136),(1,258),(3,576)]),.base (.forbidden [(2,136),(3,258),(0,576)]),.base (.forbidden [(2,136),(3,258),(1,576)]),.base (.forbidden [(3,136),(0,258),(2,576)]),.base (.forbidden [(3,136),(1,258),(2,576)]),.base (.forbidden [(3,136),(2,258),(0,576)])]
private theorem ok7440 : sourceBatch canon pool i pins db 7440 t7440=true := by decide +kernel
theorem src7448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7448 := sourceExtend h (src7440 h) ok7440
private def t7448 : Array Src := #[.base (.forbidden [(3,136),(2,258),(1,576)]),.base (.forbidden [(0,136),(1,260),(2,514)]),.base (.forbidden [(0,136),(1,260),(3,514)]),.base (.forbidden [(0,136),(2,260),(1,514)]),.base (.forbidden [(0,136),(2,260),(3,514)]),.base (.forbidden [(0,136),(3,260),(1,514)]),.base (.forbidden [(0,136),(3,260),(2,514)]),.base (.forbidden [(1,136),(0,260),(2,514)])]
private theorem ok7448 : sourceBatch canon pool i pins db 7448 t7448=true := by decide +kernel
theorem src7456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7456 := sourceExtend h (src7448 h) ok7448
private def t7456 : Array Src := #[.base (.forbidden [(1,136),(0,260),(3,514)]),.base (.forbidden [(1,136),(2,260),(0,514)]),.base (.forbidden [(1,136),(2,260),(3,514)]),.base (.forbidden [(1,136),(3,260),(0,514)]),.base (.forbidden [(1,136),(3,260),(2,514)]),.base (.forbidden [(2,136),(0,260),(1,514)]),.base (.forbidden [(2,136),(0,260),(3,514)]),.base (.forbidden [(2,136),(1,260),(0,514)])]
private theorem ok7456 : sourceBatch canon pool i pins db 7456 t7456=true := by decide +kernel
theorem src7464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7464 := sourceExtend h (src7456 h) ok7456
private def t7464 : Array Src := #[.base (.forbidden [(2,136),(1,260),(3,514)]),.base (.forbidden [(2,136),(3,260),(0,514)]),.base (.forbidden [(2,136),(3,260),(1,514)]),.base (.forbidden [(3,136),(0,260),(2,514)]),.base (.forbidden [(3,136),(1,260),(0,514)]),.base (.forbidden [(3,136),(1,260),(2,514)]),.base (.forbidden [(0,136),(1,260),(2,528)]),.base (.forbidden [(0,136),(2,260),(1,528)])]
private theorem ok7464 : sourceBatch canon pool i pins db 7464 t7464=true := by decide +kernel
theorem src7472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7472 := sourceExtend h (src7464 h) ok7464
private def t7472 : Array Src := #[.base (.forbidden [(0,136),(2,260),(3,528)]),.base (.forbidden [(0,136),(3,260),(1,528)]),.base (.forbidden [(0,136),(3,260),(2,528)]),.base (.forbidden [(1,136),(0,260),(2,528)]),.base (.forbidden [(1,136),(0,260),(3,528)]),.base (.forbidden [(1,136),(2,260),(0,528)]),.base (.forbidden [(1,136),(2,260),(3,528)]),.base (.forbidden [(1,136),(3,260),(0,528)])]
private theorem ok7472 : sourceBatch canon pool i pins db 7472 t7472=true := by decide +kernel
theorem src7480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7480 := sourceExtend h (src7472 h) ok7472
private def t7480 : Array Src := #[.base (.forbidden [(1,136),(3,260),(2,528)]),.base (.forbidden [(2,136),(0,260),(1,528)]),.base (.forbidden [(2,136),(0,260),(3,528)]),.base (.forbidden [(2,136),(1,260),(0,528)]),.base (.forbidden [(2,136),(1,260),(3,528)]),.base (.forbidden [(2,136),(3,260),(0,528)]),.base (.forbidden [(2,136),(3,260),(1,528)]),.base (.forbidden [(3,136),(0,260),(1,528)])]
private theorem ok7480 : sourceBatch canon pool i pins db 7480 t7480=true := by decide +kernel
theorem src7488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7488 := sourceExtend h (src7480 h) ok7480
end FiveSorted
