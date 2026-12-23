import FiveSortedSrc101

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6528 : Array Src := #[.base (.forbidden [(2,96),(0,136),(3,257)]),.base (.forbidden [(2,96),(1,136),(0,257)]),.base (.forbidden [(2,96),(1,136),(3,257)]),.base (.forbidden [(3,96),(0,136),(1,257)]),.base (.forbidden [(3,96),(0,136),(2,257)]),.base (.forbidden [(3,96),(1,136),(0,257)]),.base (.forbidden [(3,96),(1,136),(2,257)]),.base (.forbidden [(3,96),(2,136),(0,257)])]
private theorem ok6528 : sourceBatch canon pool i pins db 6528 t6528=true := by decide +kernel
theorem src6536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6536 := sourceExtend h (src6528 h) ok6528
private def t6536 : Array Src := #[.base (.forbidden [(3,96),(2,136),(1,257)]),.base (.forbidden [(0,96),(1,136),(2,513)]),.base (.forbidden [(0,96),(1,136),(3,513)]),.base (.forbidden [(0,96),(2,136),(1,513)]),.base (.forbidden [(0,96),(2,136),(3,513)]),.base (.forbidden [(0,96),(3,136),(1,513)]),.base (.forbidden [(1,96),(0,136),(2,513)]),.base (.forbidden [(1,96),(0,136),(3,513)])]
private theorem ok6536 : sourceBatch canon pool i pins db 6536 t6536=true := by decide +kernel
theorem src6544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6544 := sourceExtend h (src6536 h) ok6536
private def t6544 : Array Src := #[.base (.forbidden [(1,96),(2,136),(0,513)]),.base (.forbidden [(1,96),(2,136),(3,513)]),.base (.forbidden [(1,96),(3,136),(2,513)]),.base (.forbidden [(2,96),(0,136),(1,513)]),.base (.forbidden [(2,96),(1,136),(0,513)]),.base (.forbidden [(2,96),(1,136),(3,513)]),.base (.forbidden [(2,96),(3,136),(1,513)]),.base (.forbidden [(3,96),(0,136),(1,513)])]
private theorem ok6544 : sourceBatch canon pool i pins db 6544 t6544=true := by decide +kernel
theorem src6552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6552 := sourceExtend h (src6544 h) ok6544
private def t6552 : Array Src := #[.base (.forbidden [(3,96),(0,136),(2,513)]),.base (.forbidden [(3,96),(1,136),(0,513)]),.base (.forbidden [(3,96),(1,136),(2,513)]),.base (.forbidden [(3,96),(2,136),(0,513)]),.base (.forbidden [(3,96),(2,136),(1,513)]),.base (.forbidden [(0,96),(1,136),(2,768)]),.base (.forbidden [(0,96),(1,136),(3,768)]),.base (.forbidden [(0,96),(2,136),(1,768)])]
private theorem ok6552 : sourceBatch canon pool i pins db 6552 t6552=true := by decide +kernel
theorem src6560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6560 := sourceExtend h (src6552 h) ok6552
private def t6560 : Array Src := #[.base (.forbidden [(0,96),(2,136),(3,768)]),.base (.forbidden [(1,96),(0,136),(2,768)]),.base (.forbidden [(1,96),(2,136),(0,768)]),.base (.forbidden [(1,96),(2,136),(3,768)]),.base (.forbidden [(1,96),(3,136),(0,768)]),.base (.forbidden [(2,96),(0,136),(1,768)]),.base (.forbidden [(2,96),(1,136),(0,768)]),.base (.forbidden [(2,96),(1,136),(3,768)])]
private theorem ok6560 : sourceBatch canon pool i pins db 6560 t6560=true := by decide +kernel
theorem src6568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6568 := sourceExtend h (src6560 h) ok6560
private def t6568 : Array Src := #[.base (.forbidden [(3,96),(0,136),(1,768)]),.base (.forbidden [(3,96),(0,136),(2,768)]),.base (.forbidden [(3,96),(1,136),(0,768)]),.base (.forbidden [(3,96),(1,136),(2,768)]),.base (.forbidden [(3,96),(2,136),(0,768)]),.base (.forbidden [(3,96),(2,136),(1,768)]),.base (.forbidden [(0,96),(1,144),(2,258)]),.base (.forbidden [(0,96),(1,144),(3,258)])]
private theorem ok6568 : sourceBatch canon pool i pins db 6568 t6568=true := by decide +kernel
theorem src6576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6576 := sourceExtend h (src6568 h) ok6568
private def t6576 : Array Src := #[.base (.forbidden [(0,96),(2,144),(1,258)]),.base (.forbidden [(0,96),(2,144),(3,258)]),.base (.forbidden [(0,96),(3,144),(1,258)]),.base (.forbidden [(0,96),(3,144),(2,258)]),.base (.forbidden [(1,96),(0,144),(2,258)]),.base (.forbidden [(1,96),(2,144),(0,258)]),.base (.forbidden [(1,96),(2,144),(3,258)]),.base (.forbidden [(1,96),(3,144),(0,258)])]
private theorem ok6576 : sourceBatch canon pool i pins db 6576 t6576=true := by decide +kernel
theorem src6584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6584 := sourceExtend h (src6576 h) ok6576
private def t6584 : Array Src := #[.base (.forbidden [(1,96),(3,144),(2,258)]),.base (.forbidden [(2,96),(0,144),(3,258)]),.base (.forbidden [(2,96),(1,144),(0,258)]),.base (.forbidden [(2,96),(1,144),(3,258)]),.base (.forbidden [(2,96),(3,144),(0,258)]),.base (.forbidden [(2,96),(3,144),(1,258)]),.base (.forbidden [(3,96),(0,144),(1,258)]),.base (.forbidden [(3,96),(0,144),(2,258)])]
private theorem ok6584 : sourceBatch canon pool i pins db 6584 t6584=true := by decide +kernel
theorem src6592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6592 := sourceExtend h (src6584 h) ok6584
end FiveSorted
