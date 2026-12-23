import FiveSortedSrc86

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5568 : Array Src := #[.base (.forbidden [(1,68),(2,136),(3,514)]),.base (.forbidden [(2,68),(0,136),(1,514)]),.base (.forbidden [(2,68),(0,136),(3,514)]),.base (.forbidden [(2,68),(1,136),(0,514)]),.base (.forbidden [(2,68),(1,136),(3,514)]),.base (.forbidden [(3,68),(0,136),(1,514)]),.base (.forbidden [(3,68),(0,136),(2,514)]),.base (.forbidden [(3,68),(1,136),(0,514)])]
private theorem ok5568 : sourceBatch canon pool i pins db 5568 t5568=true := by decide +kernel
theorem src5576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5576 := sourceExtend h (src5568 h) ok5568
private def t5576 : Array Src := #[.base (.forbidden [(3,68),(1,136),(2,514)]),.base (.forbidden [(3,68),(2,136),(0,514)]),.base (.forbidden [(3,68),(2,136),(1,514)]),.base (.forbidden [(0,68),(1,136),(2,768)]),.base (.forbidden [(0,68),(1,136),(3,768)]),.base (.forbidden [(0,68),(2,136),(1,768)]),.base (.forbidden [(0,68),(2,136),(3,768)]),.base (.forbidden [(0,68),(3,136),(1,768)])]
private theorem ok5576 : sourceBatch canon pool i pins db 5576 t5576=true := by decide +kernel
theorem src5584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5584 := sourceExtend h (src5576 h) ok5576
private def t5584 : Array Src := #[.base (.forbidden [(1,68),(0,136),(2,768)]),.base (.forbidden [(1,68),(0,136),(3,768)]),.base (.forbidden [(1,68),(2,136),(0,768)]),.base (.forbidden [(1,68),(2,136),(3,768)]),.base (.forbidden [(2,68),(0,136),(1,768)]),.base (.forbidden [(2,68),(0,136),(3,768)]),.base (.forbidden [(2,68),(1,136),(0,768)]),.base (.forbidden [(2,68),(1,136),(3,768)])]
private theorem ok5584 : sourceBatch canon pool i pins db 5584 t5584=true := by decide +kernel
theorem src5592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5592 := sourceExtend h (src5584 h) ok5584
private def t5592 : Array Src := #[.base (.forbidden [(2,68),(3,136),(0,768)]),.base (.forbidden [(3,68),(0,136),(1,768)]),.base (.forbidden [(3,68),(0,136),(2,768)]),.base (.forbidden [(3,68),(1,136),(0,768)]),.base (.forbidden [(3,68),(1,136),(2,768)]),.base (.forbidden [(3,68),(2,136),(0,768)]),.base (.forbidden [(3,68),(2,136),(1,768)]),.base (.forbidden [(0,68),(1,144),(2,257)])]
private theorem ok5592 : sourceBatch canon pool i pins db 5592 t5592=true := by decide +kernel
theorem src5600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5600 := sourceExtend h (src5592 h) ok5592
private def t5600 : Array Src := #[.base (.forbidden [(0,68),(1,144),(3,257)]),.base (.forbidden [(0,68),(2,144),(1,257)]),.base (.forbidden [(0,68),(2,144),(3,257)]),.base (.forbidden [(0,68),(3,144),(1,257)]),.base (.forbidden [(0,68),(3,144),(2,257)]),.base (.forbidden [(1,68),(0,144),(3,257)]),.base (.forbidden [(1,68),(2,144),(0,257)]),.base (.forbidden [(1,68),(2,144),(3,257)])]
private theorem ok5600 : sourceBatch canon pool i pins db 5600 t5600=true := by decide +kernel
theorem src5608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5608 := sourceExtend h (src5600 h) ok5600
private def t5608 : Array Src := #[.base (.forbidden [(1,68),(3,144),(2,257)]),.base (.forbidden [(2,68),(0,144),(1,257)]),.base (.forbidden [(2,68),(0,144),(3,257)]),.base (.forbidden [(2,68),(1,144),(0,257)]),.base (.forbidden [(2,68),(1,144),(3,257)]),.base (.forbidden [(2,68),(3,144),(0,257)]),.base (.forbidden [(2,68),(3,144),(1,257)]),.base (.forbidden [(3,68),(0,144),(1,257)])]
private theorem ok5608 : sourceBatch canon pool i pins db 5608 t5608=true := by decide +kernel
theorem src5616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5616 := sourceExtend h (src5608 h) ok5608
private def t5616 : Array Src := #[.base (.forbidden [(3,68),(0,144),(2,257)]),.base (.forbidden [(3,68),(1,144),(0,257)]),.base (.forbidden [(3,68),(1,144),(2,257)]),.base (.forbidden [(3,68),(2,144),(0,257)]),.base (.forbidden [(3,68),(2,144),(1,257)]),.base (.forbidden [(0,68),(1,144),(2,513)]),.base (.forbidden [(0,68),(1,144),(3,513)]),.base (.forbidden [(0,68),(2,144),(1,513)])]
private theorem ok5616 : sourceBatch canon pool i pins db 5616 t5616=true := by decide +kernel
theorem src5624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5624 := sourceExtend h (src5616 h) ok5616
private def t5624 : Array Src := #[.base (.forbidden [(0,68),(2,144),(3,513)]),.base (.forbidden [(0,68),(3,144),(1,513)]),.base (.forbidden [(0,68),(3,144),(2,513)]),.base (.forbidden [(1,68),(0,144),(2,513)]),.base (.forbidden [(1,68),(2,144),(0,513)]),.base (.forbidden [(1,68),(2,144),(3,513)]),.base (.forbidden [(2,68),(0,144),(1,513)]),.base (.forbidden [(2,68),(1,144),(0,513)])]
private theorem ok5624 : sourceBatch canon pool i pins db 5624 t5624=true := by decide +kernel
theorem src5632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5632 := sourceExtend h (src5624 h) ok5624
end FiveSorted
