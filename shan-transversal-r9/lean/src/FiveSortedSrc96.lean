import FiveSortedSrc95

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6144 : Array Src := #[.base (.forbidden [(2,72),(3,384),(1,544)]),.base (.forbidden [(3,72),(2,384),(0,544)]),.base (.forbidden [(3,72),(2,384),(1,544)]),.base (.forbidden [(1,80),(0,129),(2,260)]),.base (.forbidden [(1,80),(0,129),(3,260)]),.base (.forbidden [(2,80),(0,129),(1,260)]),.base (.forbidden [(2,80),(0,129),(3,260)]),.base (.forbidden [(3,80),(0,129),(1,260)])]
private theorem ok6144 : sourceBatch canon pool i pins db 6144 t6144=true := by decide +kernel
theorem src6152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6152 := sourceExtend h (src6144 h) ok6144
private def t6152 : Array Src := #[.base (.forbidden [(3,80),(0,129),(2,260)]),.base (.forbidden [(1,80),(0,129),(2,516)]),.base (.forbidden [(1,80),(0,129),(3,516)]),.base (.forbidden [(2,80),(0,129),(1,516)]),.base (.forbidden [(2,80),(0,129),(3,516)]),.base (.forbidden [(3,80),(0,129),(1,516)]),.base (.forbidden [(3,80),(0,129),(2,516)]),.base (.forbidden [(1,80),(0,129),(2,768)])]
private theorem ok6152 : sourceBatch canon pool i pins db 6152 t6152=true := by decide +kernel
theorem src6160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6160 := sourceExtend h (src6152 h) ok6152
private def t6160 : Array Src := #[.base (.forbidden [(1,80),(0,129),(3,768)]),.base (.forbidden [(2,80),(0,129),(1,768)]),.base (.forbidden [(2,80),(0,129),(3,768)]),.base (.forbidden [(3,80),(0,129),(1,768)]),.base (.forbidden [(3,80),(0,129),(2,768)]),.base (.forbidden [(0,80),(1,130),(2,288)]),.base (.forbidden [(0,80),(1,130),(3,288)]),.base (.forbidden [(1,80),(0,130),(2,288)])]
private theorem ok6160 : sourceBatch canon pool i pins db 6160 t6160=true := by decide +kernel
theorem src6168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6168 := sourceExtend h (src6160 h) ok6160
private def t6168 : Array Src := #[.base (.forbidden [(1,80),(0,130),(3,288)]),.base (.forbidden [(2,80),(0,130),(1,288)]),.base (.forbidden [(2,80),(0,130),(3,288)]),.base (.forbidden [(2,80),(1,130),(0,288)]),.base (.forbidden [(2,80),(1,130),(3,288)]),.base (.forbidden [(3,80),(0,130),(1,288)]),.base (.forbidden [(3,80),(0,130),(2,288)]),.base (.forbidden [(3,80),(1,130),(0,288)])]
private theorem ok6168 : sourceBatch canon pool i pins db 6168 t6168=true := by decide +kernel
theorem src6176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6176 := sourceExtend h (src6168 h) ok6168
private def t6176 : Array Src := #[.base (.forbidden [(3,80),(1,130),(2,288)]),.base (.forbidden [(0,80),(1,130),(2,544)]),.base (.forbidden [(0,80),(1,130),(3,544)]),.base (.forbidden [(1,80),(0,130),(2,544)]),.base (.forbidden [(1,80),(0,130),(3,544)]),.base (.forbidden [(2,80),(0,130),(1,544)]),.base (.forbidden [(2,80),(0,130),(3,544)]),.base (.forbidden [(2,80),(1,130),(0,544)])]
private theorem ok6176 : sourceBatch canon pool i pins db 6176 t6176=true := by decide +kernel
theorem src6184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6184 := sourceExtend h (src6176 h) ok6176
private def t6184 : Array Src := #[.base (.forbidden [(2,80),(1,130),(3,544)]),.base (.forbidden [(3,80),(0,130),(1,544)]),.base (.forbidden [(3,80),(0,130),(2,544)]),.base (.forbidden [(3,80),(1,130),(0,544)]),.base (.forbidden [(3,80),(1,130),(2,544)]),.base (.forbidden [(0,80),(1,130),(2,768)]),.base (.forbidden [(0,80),(1,130),(3,768)]),.base (.forbidden [(1,80),(0,130),(2,768)])]
private theorem ok6184 : sourceBatch canon pool i pins db 6184 t6184=true := by decide +kernel
theorem src6192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6192 := sourceExtend h (src6184 h) ok6184
private def t6192 : Array Src := #[.base (.forbidden [(1,80),(0,130),(3,768)]),.base (.forbidden [(2,80),(0,130),(1,768)]),.base (.forbidden [(2,80),(0,130),(3,768)]),.base (.forbidden [(2,80),(1,130),(0,768)]),.base (.forbidden [(2,80),(1,130),(3,768)]),.base (.forbidden [(3,80),(0,130),(1,768)]),.base (.forbidden [(3,80),(0,130),(2,768)]),.base (.forbidden [(3,80),(1,130),(0,768)])]
private theorem ok6192 : sourceBatch canon pool i pins db 6192 t6192=true := by decide +kernel
theorem src6200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6200 := sourceExtend h (src6192 h) ok6192
private def t6200 : Array Src := #[.base (.forbidden [(3,80),(1,130),(2,768)]),.base (.forbidden [(0,80),(1,132),(2,257)]),.base (.forbidden [(0,80),(1,132),(3,257)]),.base (.forbidden [(0,80),(2,132),(1,257)]),.base (.forbidden [(0,80),(2,132),(3,257)]),.base (.forbidden [(1,80),(0,132),(2,257)]),.base (.forbidden [(1,80),(0,132),(3,257)]),.base (.forbidden [(1,80),(2,132),(3,257)])]
private theorem ok6200 : sourceBatch canon pool i pins db 6200 t6200=true := by decide +kernel
theorem src6208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6208 := sourceExtend h (src6200 h) ok6200
end FiveSorted
