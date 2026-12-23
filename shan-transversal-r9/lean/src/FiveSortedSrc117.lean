import FiveSortedSrc116

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7488 : Array Src := #[.base (.forbidden [(3,136),(0,260),(2,528)]),.base (.forbidden [(0,136),(1,260),(2,544)]),.base (.forbidden [(0,136),(1,260),(3,544)]),.base (.forbidden [(0,136),(2,260),(1,544)]),.base (.forbidden [(0,136),(2,260),(3,544)]),.base (.forbidden [(0,136),(3,260),(1,544)]),.base (.forbidden [(0,136),(3,260),(2,544)]),.base (.forbidden [(1,136),(0,260),(2,544)])]
private theorem ok7488 : sourceBatch canon pool i pins db 7488 t7488=true := by decide +kernel
theorem src7496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7496 := sourceExtend h (src7488 h) ok7488
private def t7496 : Array Src := #[.base (.forbidden [(1,136),(0,260),(3,544)]),.base (.forbidden [(1,136),(2,260),(0,544)]),.base (.forbidden [(1,136),(2,260),(3,544)]),.base (.forbidden [(1,136),(3,260),(0,544)]),.base (.forbidden [(1,136),(3,260),(2,544)]),.base (.forbidden [(2,136),(0,260),(1,544)]),.base (.forbidden [(2,136),(0,260),(3,544)]),.base (.forbidden [(2,136),(1,260),(0,544)])]
private theorem ok7496 : sourceBatch canon pool i pins db 7496 t7496=true := by decide +kernel
theorem src7504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7504 := sourceExtend h (src7496 h) ok7496
private def t7504 : Array Src := #[.base (.forbidden [(2,136),(1,260),(3,544)]),.base (.forbidden [(2,136),(3,260),(0,544)]),.base (.forbidden [(2,136),(3,260),(1,544)]),.base (.forbidden [(3,136),(0,260),(1,544)]),.base (.forbidden [(3,136),(0,260),(2,544)]),.base (.forbidden [(3,136),(1,260),(0,544)]),.base (.forbidden [(3,136),(1,260),(2,544)]),.base (.forbidden [(0,136),(1,260),(2,576)])]
private theorem ok7504 : sourceBatch canon pool i pins db 7504 t7504=true := by decide +kernel
theorem src7512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7512 := sourceExtend h (src7504 h) ok7504
private def t7512 : Array Src := #[.base (.forbidden [(0,136),(1,260),(3,576)]),.base (.forbidden [(0,136),(2,260),(1,576)]),.base (.forbidden [(0,136),(2,260),(3,576)]),.base (.forbidden [(0,136),(3,260),(1,576)]),.base (.forbidden [(0,136),(3,260),(2,576)]),.base (.forbidden [(1,136),(0,260),(2,576)]),.base (.forbidden [(1,136),(0,260),(3,576)]),.base (.forbidden [(1,136),(2,260),(0,576)])]
private theorem ok7512 : sourceBatch canon pool i pins db 7512 t7512=true := by decide +kernel
theorem src7520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7520 := sourceExtend h (src7512 h) ok7512
private def t7520 : Array Src := #[.base (.forbidden [(1,136),(2,260),(3,576)]),.base (.forbidden [(1,136),(3,260),(0,576)]),.base (.forbidden [(1,136),(3,260),(2,576)]),.base (.forbidden [(2,136),(0,260),(1,576)]),.base (.forbidden [(2,136),(0,260),(3,576)]),.base (.forbidden [(2,136),(1,260),(0,576)]),.base (.forbidden [(2,136),(1,260),(3,576)]),.base (.forbidden [(2,136),(3,260),(0,576)])]
private theorem ok7520 : sourceBatch canon pool i pins db 7520 t7520=true := by decide +kernel
theorem src7528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7528 := sourceExtend h (src7520 h) ok7520
private def t7528 : Array Src := #[.base (.forbidden [(3,136),(0,260),(1,576)]),.base (.forbidden [(3,136),(1,260),(0,576)]),.base (.forbidden [(0,136),(1,272),(2,516)]),.base (.forbidden [(0,136),(2,272),(1,516)]),.base (.forbidden [(0,136),(2,272),(3,516)]),.base (.forbidden [(0,136),(3,272),(1,516)]),.base (.forbidden [(0,136),(3,272),(2,516)]),.base (.forbidden [(1,136),(0,272),(2,516)])]
private theorem ok7528 : sourceBatch canon pool i pins db 7528 t7528=true := by decide +kernel
theorem src7536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7536 := sourceExtend h (src7528 h) ok7528
private def t7536 : Array Src := #[.base (.forbidden [(1,136),(0,272),(3,516)]),.base (.forbidden [(1,136),(2,272),(0,516)]),.base (.forbidden [(1,136),(2,272),(3,516)]),.base (.forbidden [(1,136),(3,272),(0,516)]),.base (.forbidden [(1,136),(3,272),(2,516)]),.base (.forbidden [(2,136),(0,272),(1,516)]),.base (.forbidden [(2,136),(0,272),(3,516)]),.base (.forbidden [(2,136),(1,272),(0,516)])]
private theorem ok7536 : sourceBatch canon pool i pins db 7536 t7536=true := by decide +kernel
theorem src7544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7544 := sourceExtend h (src7536 h) ok7536
private def t7544 : Array Src := #[.base (.forbidden [(2,136),(1,272),(3,516)]),.base (.forbidden [(2,136),(3,272),(0,516)]),.base (.forbidden [(2,136),(3,272),(1,516)]),.base (.forbidden [(3,136),(0,272),(1,516)]),.base (.forbidden [(3,136),(1,272),(0,516)]),.base (.forbidden [(3,136),(1,272),(2,516)]),.base (.forbidden [(0,136),(1,272),(2,544)]),.base (.forbidden [(0,136),(2,272),(1,544)])]
private theorem ok7544 : sourceBatch canon pool i pins db 7544 t7544=true := by decide +kernel
theorem src7552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7552 := sourceExtend h (src7544 h) ok7544
end FiveSorted
