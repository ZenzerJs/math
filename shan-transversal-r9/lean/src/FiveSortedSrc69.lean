import FiveSortedSrc68

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4416 : Array Src := #[.base (.forbidden [(2,49),(1,136),(0,516)]),.base (.forbidden [(2,49),(1,136),(3,516)]),.base (.forbidden [(3,49),(0,136),(1,516)]),.base (.forbidden [(3,49),(0,136),(2,516)]),.base (.forbidden [(3,49),(1,136),(0,516)]),.base (.forbidden [(3,49),(1,136),(2,516)]),.base (.forbidden [(3,49),(2,136),(0,516)]),.base (.forbidden [(3,49),(2,136),(1,516)])]
private theorem ok4416 : sourceBatch canon pool i pins db 4416 t4416=true := by decide +kernel
theorem src4424 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4424 := sourceExtend h (src4416 h) ok4416
private def t4424 : Array Src := #[.base (.forbidden [(0,49),(1,136),(2,576)]),.base (.forbidden [(0,49),(1,136),(3,576)]),.base (.forbidden [(0,49),(2,136),(1,576)]),.base (.forbidden [(1,49),(0,136),(2,576)]),.base (.forbidden [(1,49),(0,136),(3,576)]),.base (.forbidden [(1,49),(2,136),(0,576)]),.base (.forbidden [(2,49),(0,136),(1,576)]),.base (.forbidden [(2,49),(0,136),(3,576)])]
private theorem ok4424 : sourceBatch canon pool i pins db 4424 t4424=true := by decide +kernel
theorem src4432 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4432 := sourceExtend h (src4424 h) ok4424
private def t4432 : Array Src := #[.base (.forbidden [(2,49),(1,136),(0,576)]),.base (.forbidden [(2,49),(1,136),(3,576)]),.base (.forbidden [(3,49),(0,136),(1,576)]),.base (.forbidden [(3,49),(0,136),(2,576)]),.base (.forbidden [(3,49),(1,136),(0,576)]),.base (.forbidden [(3,49),(1,136),(2,576)]),.base (.forbidden [(3,49),(2,136),(0,576)]),.base (.forbidden [(3,49),(2,136),(1,576)])]
private theorem ok4432 : sourceBatch canon pool i pins db 4432 t4432=true := by decide +kernel
theorem src4440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4440 := sourceExtend h (src4432 h) ok4432
private def t4440 : Array Src := #[.base (.forbidden [(0,49),(1,136),(2,768)]),.base (.forbidden [(0,49),(1,136),(3,768)]),.base (.forbidden [(0,49),(2,136),(1,768)]),.base (.forbidden [(0,49),(2,136),(3,768)]),.base (.forbidden [(1,49),(0,136),(3,768)]),.base (.forbidden [(1,49),(2,136),(0,768)]),.base (.forbidden [(1,49),(2,136),(3,768)]),.base (.forbidden [(2,49),(0,136),(1,768)])]
private theorem ok4440 : sourceBatch canon pool i pins db 4440 t4440=true := by decide +kernel
theorem src4448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4448 := sourceExtend h (src4440 h) ok4440
private def t4448 : Array Src := #[.base (.forbidden [(2,49),(1,136),(0,768)]),.base (.forbidden [(2,49),(1,136),(3,768)]),.base (.forbidden [(3,49),(0,136),(1,768)]),.base (.forbidden [(3,49),(0,136),(2,768)]),.base (.forbidden [(3,49),(1,136),(0,768)]),.base (.forbidden [(3,49),(1,136),(2,768)]),.base (.forbidden [(3,49),(2,136),(0,768)]),.base (.forbidden [(3,49),(2,136),(1,768)])]
private theorem ok4448 : sourceBatch canon pool i pins db 4448 t4448=true := by decide +kernel
theorem src4456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4456 := sourceExtend h (src4448 h) ok4448
private def t4456 : Array Src := #[.base (.forbidden [(0,49),(1,192),(3,258)]),.base (.forbidden [(0,49),(2,192),(1,258)]),.base (.forbidden [(0,49),(2,192),(3,258)]),.base (.forbidden [(0,49),(3,192),(1,258)]),.base (.forbidden [(0,49),(3,192),(2,258)]),.base (.forbidden [(1,49),(2,192),(0,258)]),.base (.forbidden [(1,49),(2,192),(3,258)]),.base (.forbidden [(1,49),(3,192),(0,258)])]
private theorem ok4456 : sourceBatch canon pool i pins db 4456 t4456=true := by decide +kernel
theorem src4464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4464 := sourceExtend h (src4456 h) ok4456
private def t4464 : Array Src := #[.base (.forbidden [(1,49),(3,192),(2,258)]),.base (.forbidden [(2,49),(1,192),(0,258)]),.base (.forbidden [(2,49),(1,192),(3,258)]),.base (.forbidden [(2,49),(3,192),(0,258)]),.base (.forbidden [(3,49),(1,192),(0,258)]),.base (.forbidden [(3,49),(2,192),(0,258)]),.base (.forbidden [(3,49),(2,192),(1,258)]),.base (.forbidden [(0,49),(1,192),(3,260)])]
private theorem ok4464 : sourceBatch canon pool i pins db 4464 t4464=true := by decide +kernel
theorem src4472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4472 := sourceExtend h (src4464 h) ok4464
private def t4472 : Array Src := #[.base (.forbidden [(0,49),(2,192),(1,260)]),.base (.forbidden [(0,49),(2,192),(3,260)]),.base (.forbidden [(0,49),(3,192),(1,260)]),.base (.forbidden [(0,49),(3,192),(2,260)]),.base (.forbidden [(1,49),(2,192),(0,260)]),.base (.forbidden [(1,49),(2,192),(3,260)]),.base (.forbidden [(1,49),(3,192),(0,260)]),.base (.forbidden [(1,49),(3,192),(2,260)])]
private theorem ok4472 : sourceBatch canon pool i pins db 4472 t4472=true := by decide +kernel
theorem src4480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4480 := sourceExtend h (src4472 h) ok4472
end FiveSorted
