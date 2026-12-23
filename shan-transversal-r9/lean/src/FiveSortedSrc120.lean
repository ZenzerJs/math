import FiveSortedSrc119

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7680 : Array Src := #[.base (.forbidden [(1,136),(3,320),(2,514)]),.base (.forbidden [(2,136),(0,320),(1,514)]),.base (.forbidden [(2,136),(0,320),(3,514)]),.base (.forbidden [(2,136),(1,320),(0,514)]),.base (.forbidden [(2,136),(1,320),(3,514)]),.base (.forbidden [(2,136),(3,320),(0,514)]),.base (.forbidden [(2,136),(3,320),(1,514)]),.base (.forbidden [(3,136),(0,320),(2,514)])]
private theorem ok7680 : sourceBatch canon pool i pins db 7680 t7680=true := by decide +kernel
theorem src7688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7688 := sourceExtend h (src7680 h) ok7680
private def t7688 : Array Src := #[.base (.forbidden [(3,136),(1,320),(2,514)]),.base (.forbidden [(3,136),(2,320),(0,514)]),.base (.forbidden [(0,136),(1,320),(2,516)]),.base (.forbidden [(0,136),(1,320),(3,516)]),.base (.forbidden [(0,136),(2,320),(1,516)]),.base (.forbidden [(0,136),(3,320),(1,516)]),.base (.forbidden [(0,136),(3,320),(2,516)]),.base (.forbidden [(1,136),(0,320),(2,516)])]
private theorem ok7688 : sourceBatch canon pool i pins db 7688 t7688=true := by decide +kernel
theorem src7696 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7696 := sourceExtend h (src7688 h) ok7688
private def t7696 : Array Src := #[.base (.forbidden [(1,136),(0,320),(3,516)]),.base (.forbidden [(1,136),(2,320),(0,516)]),.base (.forbidden [(1,136),(2,320),(3,516)]),.base (.forbidden [(1,136),(3,320),(0,516)]),.base (.forbidden [(1,136),(3,320),(2,516)]),.base (.forbidden [(2,136),(0,320),(1,516)]),.base (.forbidden [(2,136),(0,320),(3,516)]),.base (.forbidden [(2,136),(1,320),(0,516)])]
private theorem ok7696 : sourceBatch canon pool i pins db 7696 t7696=true := by decide +kernel
theorem src7704 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7704 := sourceExtend h (src7696 h) ok7696
private def t7704 : Array Src := #[.base (.forbidden [(2,136),(3,320),(0,516)]),.base (.forbidden [(3,136),(0,320),(1,516)]),.base (.forbidden [(3,136),(0,320),(2,516)]),.base (.forbidden [(3,136),(1,320),(0,516)]),.base (.forbidden [(0,136),(1,320),(2,544)]),.base (.forbidden [(0,136),(1,320),(3,544)]),.base (.forbidden [(0,136),(2,320),(1,544)]),.base (.forbidden [(0,136),(3,320),(1,544)])]
private theorem ok7704 : sourceBatch canon pool i pins db 7704 t7704=true := by decide +kernel
theorem src7712 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7712 := sourceExtend h (src7704 h) ok7704
private def t7712 : Array Src := #[.base (.forbidden [(0,136),(3,320),(2,544)]),.base (.forbidden [(1,136),(0,320),(2,544)]),.base (.forbidden [(1,136),(0,320),(3,544)]),.base (.forbidden [(1,136),(2,320),(0,544)]),.base (.forbidden [(1,136),(2,320),(3,544)]),.base (.forbidden [(1,136),(3,320),(0,544)]),.base (.forbidden [(1,136),(3,320),(2,544)]),.base (.forbidden [(2,136),(0,320),(1,544)])]
private theorem ok7712 : sourceBatch canon pool i pins db 7712 t7712=true := by decide +kernel
theorem src7720 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7720 := sourceExtend h (src7712 h) ok7712
private def t7720 : Array Src := #[.base (.forbidden [(2,136),(0,320),(3,544)]),.base (.forbidden [(2,136),(1,320),(0,544)]),.base (.forbidden [(2,136),(1,320),(3,544)]),.base (.forbidden [(2,136),(3,320),(0,544)]),.base (.forbidden [(3,136),(0,320),(1,544)]),.base (.forbidden [(3,136),(1,320),(0,544)]),.base (.forbidden [(3,136),(1,320),(2,544)]),.base (.forbidden [(3,136),(2,320),(0,544)])]
private theorem ok7720 : sourceBatch canon pool i pins db 7720 t7720=true := by decide +kernel
theorem src7728 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7728 := sourceExtend h (src7720 h) ok7720
private def t7728 : Array Src := #[.base (.forbidden [(0,144),(1,257),(2,516)]),.base (.forbidden [(0,144),(1,257),(3,516)]),.base (.forbidden [(0,144),(2,257),(1,516)]),.base (.forbidden [(0,144),(2,257),(3,516)]),.base (.forbidden [(0,144),(3,257),(1,516)]),.base (.forbidden [(0,144),(3,257),(2,516)]),.base (.forbidden [(1,144),(0,257),(2,516)]),.base (.forbidden [(1,144),(0,257),(3,516)])]
private theorem ok7728 : sourceBatch canon pool i pins db 7728 t7728=true := by decide +kernel
theorem src7736 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7736 := sourceExtend h (src7728 h) ok7728
private def t7736 : Array Src := #[.base (.forbidden [(1,144),(2,257),(0,516)]),.base (.forbidden [(1,144),(2,257),(3,516)]),.base (.forbidden [(1,144),(3,257),(0,516)]),.base (.forbidden [(1,144),(3,257),(2,516)]),.base (.forbidden [(2,144),(0,257),(1,516)]),.base (.forbidden [(2,144),(0,257),(3,516)]),.base (.forbidden [(2,144),(1,257),(0,516)]),.base (.forbidden [(2,144),(1,257),(3,516)])]
private theorem ok7736 : sourceBatch canon pool i pins db 7736 t7736=true := by decide +kernel
theorem src7744 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7744 := sourceExtend h (src7736 h) ok7736
end FiveSorted
