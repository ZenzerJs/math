import FiveSortedSrc33

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2176 : Array Src := #[.base (.forbidden [(0,22),(1,136),(2,320)]),.base (.forbidden [(0,22),(1,136),(3,320)]),.base (.forbidden [(0,22),(2,136),(1,320)]),.base (.forbidden [(1,22),(0,136),(3,320)]),.base (.forbidden [(2,22),(0,136),(1,320)]),.base (.forbidden [(2,22),(0,136),(3,320)]),.base (.forbidden [(2,22),(1,136),(0,320)]),.base (.forbidden [(2,22),(1,136),(3,320)])]
private theorem ok2176 : sourceBatch canon pool i pins db 2176 t2176=true := by decide +kernel
theorem src2184 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2184 := sourceExtend h (src2176 h) ok2176
private def t2184 : Array Src := #[.base (.forbidden [(3,22),(0,136),(1,320)]),.base (.forbidden [(3,22),(1,136),(0,320)]),.base (.forbidden [(3,22),(1,136),(2,320)]),.base (.forbidden [(3,22),(2,136),(0,320)]),.base (.forbidden [(3,22),(2,136),(1,320)]),.base (.forbidden [(0,22),(1,136),(2,513)]),.base (.forbidden [(0,22),(1,136),(3,513)]),.base (.forbidden [(0,22),(2,136),(1,513)])]
private theorem ok2184 : sourceBatch canon pool i pins db 2184 t2184=true := by decide +kernel
theorem src2192 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2192 := sourceExtend h (src2184 h) ok2184
private def t2192 : Array Src := #[.base (.forbidden [(0,22),(2,136),(3,513)]),.base (.forbidden [(1,22),(0,136),(2,513)]),.base (.forbidden [(2,22),(0,136),(1,513)]),.base (.forbidden [(2,22),(1,136),(0,513)]),.base (.forbidden [(2,22),(1,136),(3,513)]),.base (.forbidden [(3,22),(0,136),(1,513)]),.base (.forbidden [(3,22),(0,136),(2,513)]),.base (.forbidden [(3,22),(1,136),(0,513)])]
private theorem ok2192 : sourceBatch canon pool i pins db 2192 t2192=true := by decide +kernel
theorem src2200 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2200 := sourceExtend h (src2192 h) ok2192
private def t2200 : Array Src := #[.base (.forbidden [(3,22),(1,136),(2,513)]),.base (.forbidden [(3,22),(2,136),(0,513)]),.base (.forbidden [(3,22),(2,136),(1,513)]),.base (.forbidden [(0,22),(1,136),(2,544)]),.base (.forbidden [(0,22),(1,136),(3,544)]),.base (.forbidden [(0,22),(2,136),(1,544)]),.base (.forbidden [(0,22),(2,136),(3,544)]),.base (.forbidden [(1,22),(0,136),(2,544)])]
private theorem ok2200 : sourceBatch canon pool i pins db 2200 t2200=true := by decide +kernel
theorem src2208 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2208 := sourceExtend h (src2200 h) ok2200
private def t2208 : Array Src := #[.base (.forbidden [(1,22),(2,136),(3,544)]),.base (.forbidden [(2,22),(0,136),(1,544)]),.base (.forbidden [(2,22),(0,136),(3,544)]),.base (.forbidden [(2,22),(1,136),(0,544)]),.base (.forbidden [(2,22),(1,136),(3,544)]),.base (.forbidden [(3,22),(1,136),(0,544)]),.base (.forbidden [(3,22),(1,136),(2,544)]),.base (.forbidden [(3,22),(2,136),(0,544)])]
private theorem ok2208 : sourceBatch canon pool i pins db 2208 t2208=true := by decide +kernel
theorem src2216 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2216 := sourceExtend h (src2208 h) ok2208
private def t2216 : Array Src := #[.base (.forbidden [(3,22),(2,136),(1,544)]),.base (.forbidden [(0,22),(1,136),(2,576)]),.base (.forbidden [(0,22),(1,136),(3,576)]),.base (.forbidden [(0,22),(2,136),(1,576)]),.base (.forbidden [(0,22),(2,136),(3,576)]),.base (.forbidden [(1,22),(0,136),(2,576)]),.base (.forbidden [(1,22),(0,136),(3,576)]),.base (.forbidden [(1,22),(2,136),(0,576)])]
private theorem ok2216 : sourceBatch canon pool i pins db 2216 t2216=true := by decide +kernel
theorem src2224 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2224 := sourceExtend h (src2216 h) ok2216
private def t2224 : Array Src := #[.base (.forbidden [(2,22),(0,136),(1,576)]),.base (.forbidden [(2,22),(0,136),(3,576)]),.base (.forbidden [(2,22),(1,136),(0,576)]),.base (.forbidden [(2,22),(1,136),(3,576)]),.base (.forbidden [(3,22),(0,136),(1,576)]),.base (.forbidden [(3,22),(0,136),(2,576)]),.base (.forbidden [(3,22),(1,136),(0,576)]),.base (.forbidden [(3,22),(1,136),(2,576)])]
private theorem ok2224 : sourceBatch canon pool i pins db 2224 t2224=true := by decide +kernel
theorem src2232 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2232 := sourceExtend h (src2224 h) ok2224
private def t2232 : Array Src := #[.base (.forbidden [(3,22),(2,136),(0,576)]),.base (.forbidden [(3,22),(2,136),(1,576)]),.base (.forbidden [(0,22),(1,136),(2,768)]),.base (.forbidden [(0,22),(1,136),(3,768)]),.base (.forbidden [(0,22),(2,136),(1,768)]),.base (.forbidden [(0,22),(2,136),(3,768)]),.base (.forbidden [(1,22),(0,136),(2,768)]),.base (.forbidden [(1,22),(0,136),(3,768)])]
private theorem ok2232 : sourceBatch canon pool i pins db 2232 t2232=true := by decide +kernel
theorem src2240 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2240 := sourceExtend h (src2232 h) ok2232
end FiveSorted
