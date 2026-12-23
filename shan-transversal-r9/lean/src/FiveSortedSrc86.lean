import FiveSortedSrc85

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5504 : Array Src := #[.base (.forbidden [(3,68),(0,129),(1,768)]),.base (.forbidden [(3,68),(0,129),(2,768)]),.base (.forbidden [(0,68),(1,130),(2,264)]),.base (.forbidden [(0,68),(1,130),(3,264)]),.base (.forbidden [(1,68),(0,130),(2,264)]),.base (.forbidden [(1,68),(0,130),(3,264)]),.base (.forbidden [(2,68),(0,130),(1,264)]),.base (.forbidden [(2,68),(0,130),(3,264)])]
private theorem ok5504 : sourceBatch canon pool i pins db 5504 t5504=true := by decide +kernel
theorem src5512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5512 := sourceExtend h (src5504 h) ok5504
private def t5512 : Array Src := #[.base (.forbidden [(2,68),(1,130),(0,264)]),.base (.forbidden [(2,68),(1,130),(3,264)]),.base (.forbidden [(3,68),(0,130),(1,264)]),.base (.forbidden [(3,68),(0,130),(2,264)]),.base (.forbidden [(3,68),(1,130),(0,264)]),.base (.forbidden [(3,68),(1,130),(2,264)]),.base (.forbidden [(0,68),(1,130),(2,520)]),.base (.forbidden [(0,68),(1,130),(3,520)])]
private theorem ok5512 : sourceBatch canon pool i pins db 5512 t5512=true := by decide +kernel
theorem src5520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5520 := sourceExtend h (src5512 h) ok5512
private def t5520 : Array Src := #[.base (.forbidden [(1,68),(0,130),(2,520)]),.base (.forbidden [(1,68),(0,130),(3,520)]),.base (.forbidden [(2,68),(0,130),(1,520)]),.base (.forbidden [(2,68),(0,130),(3,520)]),.base (.forbidden [(2,68),(1,130),(0,520)]),.base (.forbidden [(2,68),(1,130),(3,520)]),.base (.forbidden [(3,68),(0,130),(1,520)]),.base (.forbidden [(3,68),(0,130),(2,520)])]
private theorem ok5520 : sourceBatch canon pool i pins db 5520 t5520=true := by decide +kernel
theorem src5528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5528 := sourceExtend h (src5520 h) ok5520
private def t5528 : Array Src := #[.base (.forbidden [(3,68),(1,130),(0,520)]),.base (.forbidden [(3,68),(1,130),(2,520)]),.base (.forbidden [(0,68),(1,130),(2,768)]),.base (.forbidden [(0,68),(1,130),(3,768)]),.base (.forbidden [(1,68),(0,130),(2,768)]),.base (.forbidden [(1,68),(0,130),(3,768)]),.base (.forbidden [(2,68),(0,130),(1,768)]),.base (.forbidden [(2,68),(0,130),(3,768)])]
private theorem ok5528 : sourceBatch canon pool i pins db 5528 t5528=true := by decide +kernel
theorem src5536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5536 := sourceExtend h (src5528 h) ok5528
private def t5536 : Array Src := #[.base (.forbidden [(2,68),(1,130),(0,768)]),.base (.forbidden [(2,68),(1,130),(3,768)]),.base (.forbidden [(3,68),(0,130),(1,768)]),.base (.forbidden [(3,68),(0,130),(2,768)]),.base (.forbidden [(3,68),(1,130),(0,768)]),.base (.forbidden [(3,68),(1,130),(2,768)]),.base (.forbidden [(0,68),(1,136),(2,258)]),.base (.forbidden [(0,68),(1,136),(3,258)])]
private theorem ok5536 : sourceBatch canon pool i pins db 5536 t5536=true := by decide +kernel
theorem src5544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5544 := sourceExtend h (src5536 h) ok5536
private def t5544 : Array Src := #[.base (.forbidden [(0,68),(2,136),(1,258)]),.base (.forbidden [(0,68),(2,136),(3,258)]),.base (.forbidden [(1,68),(0,136),(2,258)]),.base (.forbidden [(1,68),(0,136),(3,258)]),.base (.forbidden [(1,68),(2,136),(0,258)]),.base (.forbidden [(1,68),(2,136),(3,258)]),.base (.forbidden [(1,68),(3,136),(0,258)]),.base (.forbidden [(2,68),(0,136),(1,258)])]
private theorem ok5544 : sourceBatch canon pool i pins db 5544 t5544=true := by decide +kernel
theorem src5552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5552 := sourceExtend h (src5544 h) ok5544
private def t5552 : Array Src := #[.base (.forbidden [(2,68),(0,136),(3,258)]),.base (.forbidden [(2,68),(1,136),(0,258)]),.base (.forbidden [(2,68),(1,136),(3,258)]),.base (.forbidden [(3,68),(0,136),(1,258)]),.base (.forbidden [(3,68),(0,136),(2,258)]),.base (.forbidden [(3,68),(1,136),(0,258)]),.base (.forbidden [(3,68),(1,136),(2,258)]),.base (.forbidden [(3,68),(2,136),(0,258)])]
private theorem ok5552 : sourceBatch canon pool i pins db 5552 t5552=true := by decide +kernel
theorem src5560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5560 := sourceExtend h (src5552 h) ok5552
private def t5560 : Array Src := #[.base (.forbidden [(3,68),(2,136),(1,258)]),.base (.forbidden [(0,68),(1,136),(2,514)]),.base (.forbidden [(0,68),(1,136),(3,514)]),.base (.forbidden [(0,68),(2,136),(1,514)]),.base (.forbidden [(0,68),(2,136),(3,514)]),.base (.forbidden [(1,68),(0,136),(2,514)]),.base (.forbidden [(1,68),(0,136),(3,514)]),.base (.forbidden [(1,68),(2,136),(0,514)])]
private theorem ok5560 : sourceBatch canon pool i pins db 5560 t5560=true := by decide +kernel
theorem src5568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5568 := sourceExtend h (src5560 h) ok5560
end FiveSorted
