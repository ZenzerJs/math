import FiveSortedSrc147

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t9472 : Array Src := #[.base (.forbidden [(1,36),(3,80),(0,130),(2,520)]),.base (.forbidden [(2,36),(0,80),(1,130),(3,520)]),.base (.forbidden [(2,36),(1,80),(0,130),(3,520)]),.base (.forbidden [(2,36),(3,80),(0,130),(1,520)]),.base (.forbidden [(2,36),(3,80),(1,130),(0,520)]),.base (.forbidden [(3,36),(0,80),(1,130),(2,520)]),.base (.forbidden [(3,36),(1,80),(0,130),(2,520)]),.base (.forbidden [(3,36),(2,80),(1,130),(0,520)])]
private theorem ok9472 : sourceBatch canon pool i pins db 9472 t9472=true := by decide +kernel
theorem src9480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9480 := sourceExtend h (src9472 h) ok9472
private def t9480 : Array Src := #[.base (.forbidden [(0,36),(1,80),(2,136),(3,257)]),.base (.forbidden [(0,36),(2,80),(1,136),(3,257)]),.base (.forbidden [(0,36),(3,80),(1,136),(2,257)]),.base (.forbidden [(0,36),(3,80),(2,136),(1,257)]),.base (.forbidden [(1,36),(0,80),(2,136),(3,257)]),.base (.forbidden [(1,36),(2,80),(0,136),(3,257)]),.base (.forbidden [(1,36),(3,80),(0,136),(2,257)]),.base (.forbidden [(2,36),(0,80),(1,136),(3,257)])]
private theorem ok9480 : sourceBatch canon pool i pins db 9480 t9480=true := by decide +kernel
theorem src9488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9488 := sourceExtend h (src9480 h) ok9480
private def t9488 : Array Src := #[.base (.forbidden [(2,36),(3,80),(1,136),(0,257)]),.base (.forbidden [(3,36),(0,80),(2,136),(1,257)]),.base (.forbidden [(0,36),(1,80),(2,136),(3,258)]),.base (.forbidden [(0,36),(2,80),(1,136),(3,258)]),.base (.forbidden [(0,36),(3,80),(1,136),(2,258)]),.base (.forbidden [(1,36),(2,80),(0,136),(3,258)]),.base (.forbidden [(1,36),(3,80),(2,136),(0,258)]),.base (.forbidden [(2,36),(0,80),(1,136),(3,258)])]
private theorem ok9488 : sourceBatch canon pool i pins db 9488 t9488=true := by decide +kernel
theorem src9496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9496 := sourceExtend h (src9488 h) ok9488
private def t9496 : Array Src := #[.base (.forbidden [(2,36),(1,80),(0,136),(3,258)]),.base (.forbidden [(3,36),(0,80),(1,136),(2,258)]),.base (.forbidden [(3,36),(1,80),(2,136),(0,258)]),.base (.forbidden [(0,36),(1,80),(2,136),(3,513)]),.base (.forbidden [(0,36),(2,80),(1,136),(3,513)]),.base (.forbidden [(0,36),(3,80),(1,136),(2,513)]),.base (.forbidden [(1,36),(0,80),(2,136),(3,513)]),.base (.forbidden [(1,36),(3,80),(0,136),(2,513)])]
private theorem ok9496 : sourceBatch canon pool i pins db 9496 t9496=true := by decide +kernel
theorem src9504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9504 := sourceExtend h (src9496 h) ok9496
private def t9504 : Array Src := #[.base (.forbidden [(2,36),(0,80),(1,136),(3,513)]),.base (.forbidden [(2,36),(1,80),(0,136),(3,513)]),.base (.forbidden [(3,36),(0,80),(1,136),(2,513)]),.base (.forbidden [(0,36),(1,80),(2,136),(3,514)]),.base (.forbidden [(0,36),(3,80),(1,136),(2,514)]),.base (.forbidden [(1,36),(0,80),(2,136),(3,514)]),.base (.forbidden [(1,36),(3,80),(0,136),(2,514)]),.base (.forbidden [(2,36),(0,80),(1,136),(3,514)])]
private theorem ok9504 : sourceBatch canon pool i pins db 9504 t9504=true := by decide +kernel
theorem src9512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9512 := sourceExtend h (src9504 h) ok9504
private def t9512 : Array Src := #[.base (.forbidden [(3,36),(0,80),(1,136),(2,514)]),.base (.forbidden [(3,36),(1,80),(2,136),(0,514)]),.base (.forbidden [(1,36),(3,80),(2,257),(0,514)]),.base (.forbidden [(2,36),(0,80),(1,257),(3,514)]),.base (.forbidden [(2,36),(0,80),(3,257),(1,514)]),.base (.forbidden [(2,36),(3,80),(1,257),(0,514)]),.base (.forbidden [(3,36),(1,80),(0,257),(2,514)]),.base (.forbidden [(3,36),(2,80),(1,257),(0,514)])]
private theorem ok9512 : sourceBatch canon pool i pins db 9512 t9512=true := by decide +kernel
theorem src9520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9520 := sourceExtend h (src9512 h) ok9512
private def t9520 : Array Src := #[.base (.forbidden [(1,36),(3,80),(0,257),(2,520)]),.base (.forbidden [(2,36),(1,80),(3,257),(0,520)]),.base (.forbidden [(2,36),(3,80),(0,257),(1,520)]),.base (.forbidden [(3,36),(0,80),(1,257),(2,520)]),.base (.forbidden [(3,36),(1,80),(0,257),(2,520)]),.base (.forbidden [(3,36),(2,80),(1,257),(0,520)]),.base (.forbidden [(0,36),(1,80),(3,258),(2,513)]),.base (.forbidden [(1,36),(2,80),(0,258),(3,513)])]
private theorem ok9520 : sourceBatch canon pool i pins db 9520 t9520=true := by decide +kernel
theorem src9528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9528 := sourceExtend h (src9520 h) ok9520
private def t9528 : Array Src := #[.base (.forbidden [(2,36),(1,80),(0,258),(3,513)]),.base (.forbidden [(0,36),(1,80),(2,258),(3,520)]),.base (.forbidden [(1,36),(2,80),(0,258),(3,520)]),.base (.forbidden [(1,36),(2,80),(3,258),(0,520)]),.base (.forbidden [(2,36),(0,80),(3,258),(1,520)]),.base (.forbidden [(2,36),(1,80),(3,258),(0,520)]),.base (.forbidden [(2,36),(3,80),(0,258),(1,520)]),.base (.forbidden [(2,36),(3,80),(1,258),(0,520)])]
private theorem ok9528 : sourceBatch canon pool i pins db 9528 t9528=true := by decide +kernel
theorem src9536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 9536 := sourceExtend h (src9528 h) ok9528
end FiveSorted
