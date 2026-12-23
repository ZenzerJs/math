import FiveSortedSrc32

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2112 : Array Src := #[.base (.forbidden [(3,22),(0,129),(1,288)]),.base (.forbidden [(3,22),(0,129),(2,288)]),.base (.forbidden [(1,22),(0,129),(2,320)]),.base (.forbidden [(1,22),(0,129),(3,320)]),.base (.forbidden [(2,22),(0,129),(1,320)]),.base (.forbidden [(2,22),(0,129),(3,320)]),.base (.forbidden [(3,22),(0,129),(1,320)]),.base (.forbidden [(3,22),(0,129),(2,320)])]
private theorem ok2112 : sourceBatch canon pool i pins db 2112 t2112=true := by decide +kernel
theorem src2120 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2120 := sourceExtend h (src2112 h) ok2112
private def t2120 : Array Src := #[.base (.forbidden [(1,22),(0,129),(2,520)]),.base (.forbidden [(1,22),(0,129),(3,520)]),.base (.forbidden [(2,22),(0,129),(1,520)]),.base (.forbidden [(2,22),(0,129),(3,520)]),.base (.forbidden [(3,22),(0,129),(1,520)]),.base (.forbidden [(3,22),(0,129),(2,520)]),.base (.forbidden [(1,22),(0,129),(2,544)]),.base (.forbidden [(1,22),(0,129),(3,544)])]
private theorem ok2120 : sourceBatch canon pool i pins db 2120 t2120=true := by decide +kernel
theorem src2128 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2128 := sourceExtend h (src2120 h) ok2120
private def t2128 : Array Src := #[.base (.forbidden [(2,22),(0,129),(1,544)]),.base (.forbidden [(2,22),(0,129),(3,544)]),.base (.forbidden [(3,22),(0,129),(1,544)]),.base (.forbidden [(3,22),(0,129),(2,544)]),.base (.forbidden [(1,22),(0,129),(2,576)]),.base (.forbidden [(1,22),(0,129),(3,576)]),.base (.forbidden [(2,22),(0,129),(1,576)]),.base (.forbidden [(2,22),(0,129),(3,576)])]
private theorem ok2128 : sourceBatch canon pool i pins db 2128 t2128=true := by decide +kernel
theorem src2136 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2136 := sourceExtend h (src2128 h) ok2128
private def t2136 : Array Src := #[.base (.forbidden [(3,22),(0,129),(1,576)]),.base (.forbidden [(3,22),(0,129),(2,576)]),.base (.forbidden [(1,22),(0,129),(2,768)]),.base (.forbidden [(1,22),(0,129),(3,768)]),.base (.forbidden [(2,22),(0,129),(1,768)]),.base (.forbidden [(2,22),(0,129),(3,768)]),.base (.forbidden [(2,22),(1,129),(3,768)]),.base (.forbidden [(3,22),(0,129),(1,768)])]
private theorem ok2136 : sourceBatch canon pool i pins db 2136 t2136=true := by decide +kernel
theorem src2144 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2144 := sourceExtend h (src2136 h) ok2136
private def t2144 : Array Src := #[.base (.forbidden [(3,22),(0,129),(2,768)]),.base (.forbidden [(0,22),(1,136),(2,257)]),.base (.forbidden [(0,22),(1,136),(3,257)]),.base (.forbidden [(0,22),(2,136),(1,257)]),.base (.forbidden [(0,22),(2,136),(3,257)]),.base (.forbidden [(0,22),(3,136),(2,257)]),.base (.forbidden [(1,22),(0,136),(2,257)]),.base (.forbidden [(1,22),(0,136),(3,257)])]
private theorem ok2144 : sourceBatch canon pool i pins db 2144 t2144=true := by decide +kernel
theorem src2152 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2152 := sourceExtend h (src2144 h) ok2144
private def t2152 : Array Src := #[.base (.forbidden [(2,22),(0,136),(1,257)]),.base (.forbidden [(2,22),(0,136),(3,257)]),.base (.forbidden [(2,22),(1,136),(0,257)]),.base (.forbidden [(2,22),(1,136),(3,257)]),.base (.forbidden [(3,22),(1,136),(0,257)]),.base (.forbidden [(3,22),(1,136),(2,257)]),.base (.forbidden [(3,22),(2,136),(0,257)]),.base (.forbidden [(3,22),(2,136),(1,257)])]
private theorem ok2152 : sourceBatch canon pool i pins db 2152 t2152=true := by decide +kernel
theorem src2160 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2160 := sourceExtend h (src2152 h) ok2152
private def t2160 : Array Src := #[.base (.forbidden [(0,22),(1,136),(2,288)]),.base (.forbidden [(0,22),(1,136),(3,288)]),.base (.forbidden [(0,22),(2,136),(1,288)]),.base (.forbidden [(0,22),(2,136),(3,288)]),.base (.forbidden [(0,22),(3,136),(1,288)]),.base (.forbidden [(1,22),(0,136),(2,288)]),.base (.forbidden [(1,22),(0,136),(3,288)]),.base (.forbidden [(2,22),(0,136),(3,288)])]
private theorem ok2160 : sourceBatch canon pool i pins db 2160 t2160=true := by decide +kernel
theorem src2168 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2168 := sourceExtend h (src2160 h) ok2160
private def t2168 : Array Src := #[.base (.forbidden [(2,22),(1,136),(0,288)]),.base (.forbidden [(2,22),(1,136),(3,288)]),.base (.forbidden [(3,22),(0,136),(1,288)]),.base (.forbidden [(3,22),(0,136),(2,288)]),.base (.forbidden [(3,22),(1,136),(0,288)]),.base (.forbidden [(3,22),(1,136),(2,288)]),.base (.forbidden [(3,22),(2,136),(0,288)]),.base (.forbidden [(3,22),(2,136),(1,288)])]
private theorem ok2168 : sourceBatch canon pool i pins db 2168 t2168=true := by decide +kernel
theorem src2176 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2176 := sourceExtend h (src2168 h) ok2168
end FiveSorted
