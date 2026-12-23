import FiveSortedSrc31

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2048 : Array Src := #[.base (.forbidden [(2,22),(0,96),(1,264)]),.base (.forbidden [(2,22),(0,96),(3,264)]),.base (.forbidden [(2,22),(1,96),(3,264)]),.base (.forbidden [(3,22),(0,96),(1,264)]),.base (.forbidden [(3,22),(0,96),(2,264)]),.base (.forbidden [(3,22),(1,96),(0,264)]),.base (.forbidden [(3,22),(1,96),(2,264)]),.base (.forbidden [(3,22),(2,96),(0,264)])]
private theorem ok2048 : sourceBatch canon pool i pins db 2048 t2048=true := by decide +kernel
theorem src2056 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2056 := sourceExtend h (src2048 h) ok2048
private def t2056 : Array Src := #[.base (.forbidden [(0,22),(1,96),(2,384)]),.base (.forbidden [(0,22),(1,96),(3,384)]),.base (.forbidden [(0,22),(2,96),(3,384)]),.base (.forbidden [(0,22),(3,96),(2,384)]),.base (.forbidden [(1,22),(0,96),(2,384)]),.base (.forbidden [(1,22),(0,96),(3,384)]),.base (.forbidden [(1,22),(2,96),(3,384)]),.base (.forbidden [(1,22),(3,96),(2,384)])]
private theorem ok2056 : sourceBatch canon pool i pins db 2056 t2056=true := by decide +kernel
theorem src2064 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2064 := sourceExtend h (src2056 h) ok2056
private def t2064 : Array Src := #[.base (.forbidden [(2,22),(0,96),(3,384)]),.base (.forbidden [(2,22),(1,96),(3,384)]),.base (.forbidden [(3,22),(0,96),(2,384)]),.base (.forbidden [(3,22),(1,96),(2,384)]),.base (.forbidden [(0,22),(2,96),(1,513)]),.base (.forbidden [(0,22),(2,96),(3,513)]),.base (.forbidden [(2,22),(0,96),(1,513)]),.base (.forbidden [(2,22),(1,96),(0,513)])]
private theorem ok2064 : sourceBatch canon pool i pins db 2064 t2064=true := by decide +kernel
theorem src2072 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2072 := sourceExtend h (src2064 h) ok2064
private def t2072 : Array Src := #[.base (.forbidden [(3,22),(0,96),(1,513)]),.base (.forbidden [(3,22),(0,96),(2,513)]),.base (.forbidden [(3,22),(1,96),(0,513)]),.base (.forbidden [(0,22),(1,96),(3,520)]),.base (.forbidden [(0,22),(3,96),(2,520)]),.base (.forbidden [(1,22),(0,96),(2,520)]),.base (.forbidden [(1,22),(3,96),(2,520)]),.base (.forbidden [(2,22),(1,96),(3,520)])]
private theorem ok2072 : sourceBatch canon pool i pins db 2072 t2072=true := by decide +kernel
theorem src2080 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2080 := sourceExtend h (src2072 h) ok2072
private def t2080 : Array Src := #[.base (.forbidden [(2,22),(3,96),(0,520)]),.base (.forbidden [(3,22),(0,96),(1,520)]),.base (.forbidden [(3,22),(0,96),(2,520)]),.base (.forbidden [(3,22),(1,96),(2,520)]),.base (.forbidden [(0,22),(1,96),(3,640)]),.base (.forbidden [(0,22),(2,96),(3,640)]),.base (.forbidden [(1,22),(0,96),(3,640)]),.base (.forbidden [(1,22),(2,96),(3,640)])]
private theorem ok2080 : sourceBatch canon pool i pins db 2080 t2080=true := by decide +kernel
theorem src2088 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2088 := sourceExtend h (src2080 h) ok2080
private def t2088 : Array Src := #[.base (.forbidden [(2,22),(0,96),(3,640)]),.base (.forbidden [(2,22),(1,96),(3,640)]),.base (.forbidden [(0,22),(3,96),(2,768)]),.base (.forbidden [(1,22),(2,96),(0,768)]),.base (.forbidden [(1,22),(3,96),(0,768)]),.base (.forbidden [(2,22),(0,96),(1,768)]),.base (.forbidden [(2,22),(1,96),(0,768)]),.base (.forbidden [(2,22),(3,96),(0,768)])]
private theorem ok2088 : sourceBatch canon pool i pins db 2088 t2088=true := by decide +kernel
theorem src2096 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2096 := sourceExtend h (src2088 h) ok2088
private def t2096 : Array Src := #[.base (.forbidden [(2,22),(3,96),(1,768)]),.base (.forbidden [(3,22),(0,96),(2,768)]),.base (.forbidden [(3,22),(1,96),(0,768)]),.base (.forbidden [(3,22),(1,96),(2,768)]),.base (.forbidden [(3,22),(2,96),(0,768)]),.base (.forbidden [(3,22),(2,96),(1,768)]),.base (.forbidden [(1,22),(0,129),(2,264)]),.base (.forbidden [(1,22),(0,129),(3,264)])]
private theorem ok2096 : sourceBatch canon pool i pins db 2096 t2096=true := by decide +kernel
theorem src2104 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2104 := sourceExtend h (src2096 h) ok2096
private def t2104 : Array Src := #[.base (.forbidden [(2,22),(0,129),(1,264)]),.base (.forbidden [(2,22),(0,129),(3,264)]),.base (.forbidden [(3,22),(0,129),(1,264)]),.base (.forbidden [(3,22),(0,129),(2,264)]),.base (.forbidden [(1,22),(0,129),(2,288)]),.base (.forbidden [(1,22),(0,129),(3,288)]),.base (.forbidden [(2,22),(0,129),(1,288)]),.base (.forbidden [(2,22),(0,129),(3,288)])]
private theorem ok2104 : sourceBatch canon pool i pins db 2104 t2104=true := by decide +kernel
theorem src2112 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2112 := sourceExtend h (src2104 h) ok2104
end FiveSorted
