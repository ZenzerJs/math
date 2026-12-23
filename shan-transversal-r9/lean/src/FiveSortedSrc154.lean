import FiveSortedSrc153

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9856 : Array Src := #[.base (.forbidden [(3,80),(0,136),(2,257),(1,514)]),.base (.forbidden [(3,80),(1,136),(0,257),(2,514)]),.base (.forbidden [(0,80),(1,136),(2,258),(3,513)]),.base (.forbidden [(0,80),(1,136),(3,258),(2,513)]),.base (.forbidden [(0,80),(2,136),(3,258),(1,513)]),.base (.forbidden [(1,80),(2,136),(0,258),(3,513)]),.base (.forbidden [(1,80),(2,136),(3,258),(0,513)]),.base (.forbidden [(2,80),(0,136),(1,258),(3,513)])]
private theorem ok9856 : sourceBatch canon pool i pins db 9856 t9856=true := by decide +kernel
theorem src9864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9864 := sourceExtend h (src9856 h) ok9856
private def t9864 : Array Src := #[.base (.forbidden [(2,80),(0,136),(3,258),(1,513)]),.base (.forbidden [(2,80),(1,136),(0,258),(3,513)]),.base (.forbidden [(2,80),(1,136),(3,258),(0,513)]),.base (.forbidden [(3,80),(0,136),(1,258),(2,513)]),.base (.forbidden [(3,80),(0,136),(2,258),(1,513)]),.base (.forbidden [(3,80),(1,136),(0,258),(2,513)]),.base (.forbidden [(3,80),(1,136),(2,258),(0,513)]),.base (.forbidden [(3,80),(2,136),(0,258),(1,513)])]
private theorem ok9864 : sourceBatch canon pool i pins db 9864 t9864=true := by decide +kernel
theorem src9872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9872 := sourceExtend h (src9864 h) ok9864
private def t9872 : Array Src := #[.base (.forbidden [(1,96),(0,129),(2,258),(3,516)]),.base (.forbidden [(1,96),(0,129),(3,258),(2,516)]),.base (.forbidden [(2,96),(0,129),(1,258),(3,516)]),.base (.forbidden [(2,96),(0,129),(3,258),(1,516)]),.base (.forbidden [(3,96),(0,129),(1,258),(2,516)]),.base (.forbidden [(3,96),(0,129),(2,258),(1,516)]),.base (.forbidden [(1,96),(0,129),(2,260),(3,514)]),.base (.forbidden [(1,96),(0,129),(3,260),(2,514)])]
private theorem ok9872 : sourceBatch canon pool i pins db 9872 t9872=true := by decide +kernel
theorem src9880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9880 := sourceExtend h (src9872 h) ok9872
private def t9880 : Array Src := #[.base (.forbidden [(2,96),(0,129),(1,260),(3,514)]),.base (.forbidden [(2,96),(0,129),(3,260),(1,514)]),.base (.forbidden [(3,96),(0,129),(1,260),(2,514)]),.base (.forbidden [(3,96),(0,129),(2,260),(1,514)]),.base (.forbidden [(0,96),(1,130),(2,257),(3,516)]),.base (.forbidden [(1,96),(0,130),(2,257),(3,516)]),.base (.forbidden [(1,96),(0,130),(3,257),(2,516)]),.base (.forbidden [(2,96),(0,130),(1,257),(3,516)])]
private theorem ok9880 : sourceBatch canon pool i pins db 9880 t9880=true := by decide +kernel
theorem src9888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9888 := sourceExtend h (src9880 h) ok9880
private def t9888 : Array Src := #[.base (.forbidden [(2,96),(0,130),(3,257),(1,516)]),.base (.forbidden [(2,96),(1,130),(3,257),(0,516)]),.base (.forbidden [(3,96),(0,130),(1,257),(2,516)]),.base (.forbidden [(3,96),(0,130),(2,257),(1,516)]),.base (.forbidden [(3,96),(1,130),(2,257),(0,516)]),.base (.forbidden [(0,96),(1,130),(2,260),(3,513)]),.base (.forbidden [(1,96),(0,130),(2,260),(3,513)]),.base (.forbidden [(1,96),(0,130),(3,260),(2,513)])]
private theorem ok9888 : sourceBatch canon pool i pins db 9888 t9888=true := by decide +kernel
theorem src9896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9896 := sourceExtend h (src9888 h) ok9888
private def t9896 : Array Src := #[.base (.forbidden [(2,96),(0,130),(3,260),(1,513)]),.base (.forbidden [(2,96),(1,130),(0,260),(3,513)]),.base (.forbidden [(3,96),(0,130),(1,260),(2,513)]),.base (.forbidden [(3,96),(0,130),(2,260),(1,513)]),.base (.forbidden [(0,96),(1,132),(2,257),(3,514)]),.base (.forbidden [(0,96),(1,132),(3,257),(2,514)]),.base (.forbidden [(0,96),(2,132),(1,257),(3,514)]),.base (.forbidden [(1,96),(0,132),(2,257),(3,514)])]
private theorem ok9896 : sourceBatch canon pool i pins db 9896 t9896=true := by decide +kernel
theorem src9904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9904 := sourceExtend h (src9896 h) ok9896
private def t9904 : Array Src := #[.base (.forbidden [(1,96),(0,132),(3,257),(2,514)]),.base (.forbidden [(2,96),(0,132),(1,257),(3,514)]),.base (.forbidden [(2,96),(0,132),(3,257),(1,514)]),.base (.forbidden [(2,96),(1,132),(0,257),(3,514)]),.base (.forbidden [(2,96),(1,132),(3,257),(0,514)]),.base (.forbidden [(3,96),(0,132),(1,257),(2,514)]),.base (.forbidden [(3,96),(0,132),(2,257),(1,514)]),.base (.forbidden [(3,96),(1,132),(0,257),(2,514)])]
private theorem ok9904 : sourceBatch canon pool i pins db 9904 t9904=true := by decide +kernel
theorem src9912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9912 := sourceExtend h (src9904 h) ok9904
private def t9912 : Array Src := #[.base (.forbidden [(3,96),(1,132),(2,257),(0,514)]),.base (.forbidden [(3,96),(2,132),(1,257),(0,514)]),.base (.forbidden [(0,96),(1,132),(2,258),(3,513)]),.base (.forbidden [(0,96),(1,132),(3,258),(2,513)]),.base (.forbidden [(0,96),(2,132),(3,258),(1,513)]),.base (.forbidden [(1,96),(0,132),(2,258),(3,513)]),.base (.forbidden [(1,96),(0,132),(3,258),(2,513)]),.base (.forbidden [(1,96),(2,132),(0,258),(3,513)])]
private theorem ok9912 : sourceBatch canon pool i pins db 9912 t9912=true := by decide +kernel
theorem src9920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9920 := sourceExtend h (src9912 h) ok9912
end FiveSorted
