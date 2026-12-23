import FiveSortedSrc100

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6464 : Array Src := #[.base (.forbidden [(1,96),(3,129),(2,264)]),.base (.forbidden [(2,96),(0,129),(1,264)]),.base (.forbidden [(2,96),(0,129),(3,264)]),.base (.forbidden [(3,96),(0,129),(1,264)]),.base (.forbidden [(3,96),(0,129),(2,264)]),.base (.forbidden [(1,96),(0,129),(2,520)]),.base (.forbidden [(1,96),(0,129),(3,520)]),.base (.forbidden [(2,96),(0,129),(1,520)])]
private theorem ok6464 : sourceBatch canon pool i pins db 6464 t6464=true := by decide +kernel
theorem src6472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6472 := sourceExtend h (src6464 h) ok6464
private def t6472 : Array Src := #[.base (.forbidden [(2,96),(0,129),(3,520)]),.base (.forbidden [(3,96),(0,129),(1,520)]),.base (.forbidden [(3,96),(0,129),(2,520)]),.base (.forbidden [(1,96),(0,129),(2,768)]),.base (.forbidden [(1,96),(0,129),(3,768)]),.base (.forbidden [(2,96),(0,129),(1,768)]),.base (.forbidden [(2,96),(0,129),(3,768)]),.base (.forbidden [(3,96),(0,129),(1,768)])]
private theorem ok6472 : sourceBatch canon pool i pins db 6472 t6472=true := by decide +kernel
theorem src6480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6480 := sourceExtend h (src6472 h) ok6472
private def t6480 : Array Src := #[.base (.forbidden [(3,96),(0,129),(2,768)]),.base (.forbidden [(0,96),(1,130),(2,272)]),.base (.forbidden [(0,96),(1,130),(3,272)]),.base (.forbidden [(1,96),(0,130),(2,272)]),.base (.forbidden [(1,96),(0,130),(3,272)]),.base (.forbidden [(2,96),(0,130),(1,272)]),.base (.forbidden [(2,96),(0,130),(3,272)]),.base (.forbidden [(2,96),(1,130),(0,272)])]
private theorem ok6480 : sourceBatch canon pool i pins db 6480 t6480=true := by decide +kernel
theorem src6488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6488 := sourceExtend h (src6480 h) ok6480
private def t6488 : Array Src := #[.base (.forbidden [(2,96),(1,130),(3,272)]),.base (.forbidden [(3,96),(0,130),(1,272)]),.base (.forbidden [(3,96),(0,130),(2,272)]),.base (.forbidden [(3,96),(1,130),(0,272)]),.base (.forbidden [(3,96),(1,130),(2,272)]),.base (.forbidden [(3,96),(2,130),(1,272)]),.base (.forbidden [(0,96),(1,130),(2,528)]),.base (.forbidden [(0,96),(1,130),(3,528)])]
private theorem ok6488 : sourceBatch canon pool i pins db 6488 t6488=true := by decide +kernel
theorem src6496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6496 := sourceExtend h (src6488 h) ok6488
private def t6496 : Array Src := #[.base (.forbidden [(1,96),(0,130),(2,528)]),.base (.forbidden [(1,96),(0,130),(3,528)]),.base (.forbidden [(2,96),(0,130),(1,528)]),.base (.forbidden [(2,96),(0,130),(3,528)]),.base (.forbidden [(2,96),(1,130),(0,528)]),.base (.forbidden [(2,96),(1,130),(3,528)]),.base (.forbidden [(3,96),(0,130),(1,528)]),.base (.forbidden [(3,96),(0,130),(2,528)])]
private theorem ok6496 : sourceBatch canon pool i pins db 6496 t6496=true := by decide +kernel
theorem src6504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6504 := sourceExtend h (src6496 h) ok6496
private def t6504 : Array Src := #[.base (.forbidden [(3,96),(1,130),(0,528)]),.base (.forbidden [(3,96),(1,130),(2,528)]),.base (.forbidden [(0,96),(1,130),(2,768)]),.base (.forbidden [(0,96),(1,130),(3,768)]),.base (.forbidden [(1,96),(0,130),(2,768)]),.base (.forbidden [(1,96),(0,130),(3,768)]),.base (.forbidden [(2,96),(0,130),(1,768)]),.base (.forbidden [(2,96),(0,130),(3,768)])]
private theorem ok6504 : sourceBatch canon pool i pins db 6504 t6504=true := by decide +kernel
theorem src6512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6512 := sourceExtend h (src6504 h) ok6504
private def t6512 : Array Src := #[.base (.forbidden [(2,96),(1,130),(0,768)]),.base (.forbidden [(2,96),(1,130),(3,768)]),.base (.forbidden [(3,96),(0,130),(1,768)]),.base (.forbidden [(3,96),(0,130),(2,768)]),.base (.forbidden [(3,96),(1,130),(0,768)]),.base (.forbidden [(3,96),(1,130),(2,768)]),.base (.forbidden [(0,96),(1,136),(2,257)]),.base (.forbidden [(0,96),(1,136),(3,257)])]
private theorem ok6512 : sourceBatch canon pool i pins db 6512 t6512=true := by decide +kernel
theorem src6520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6520 := sourceExtend h (src6512 h) ok6512
private def t6520 : Array Src := #[.base (.forbidden [(0,96),(2,136),(1,257)]),.base (.forbidden [(0,96),(2,136),(3,257)]),.base (.forbidden [(1,96),(0,136),(2,257)]),.base (.forbidden [(1,96),(0,136),(3,257)]),.base (.forbidden [(1,96),(2,136),(0,257)]),.base (.forbidden [(1,96),(2,136),(3,257)]),.base (.forbidden [(1,96),(3,136),(2,257)]),.base (.forbidden [(2,96),(0,136),(1,257)])]
private theorem ok6520 : sourceBatch canon pool i pins db 6520 t6520=true := by decide +kernel
theorem src6528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6528 := sourceExtend h (src6520 h) ok6520
end FiveSorted
