import FiveSortedSrc30

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t1984 : Array Src := #[.base (.forbidden [(3,22),(0,72),(1,513)]),.base (.forbidden [(3,22),(1,72),(0,513)]),.base (.forbidden [(0,22),(1,72),(2,544)]),.base (.forbidden [(0,22),(3,72),(1,544)]),.base (.forbidden [(1,22),(2,72),(3,544)]),.base (.forbidden [(1,22),(3,72),(2,544)]),.base (.forbidden [(2,22),(3,72),(0,544)]),.base (.forbidden [(3,22),(0,72),(1,544)])]
private theorem ok1984 : sourceBatch canon pool i pins db 1984 t1984=true := by decide +kernel
theorem src1992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 1992 := sourceExtend h (src1984 h) ok1984
private def t1992 : Array Src := #[.base (.forbidden [(3,22),(1,72),(0,544)]),.base (.forbidden [(3,22),(2,72),(0,544)]),.base (.forbidden [(0,22),(1,72),(3,640)]),.base (.forbidden [(0,22),(2,72),(3,640)]),.base (.forbidden [(1,22),(0,72),(3,640)]),.base (.forbidden [(1,22),(2,72),(3,640)]),.base (.forbidden [(2,22),(0,72),(3,640)]),.base (.forbidden [(2,22),(1,72),(3,640)])]
private theorem ok1992 : sourceBatch canon pool i pins db 1992 t1992=true := by decide +kernel
theorem src2000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2000 := sourceExtend h (src1992 h) ok1992
private def t2000 : Array Src := #[.base (.forbidden [(0,22),(2,72),(1,768)]),.base (.forbidden [(1,22),(0,72),(2,768)]),.base (.forbidden [(1,22),(0,72),(3,768)]),.base (.forbidden [(1,22),(2,72),(0,768)]),.base (.forbidden [(1,22),(3,72),(0,768)]),.base (.forbidden [(2,22),(0,72),(1,768)]),.base (.forbidden [(2,22),(0,72),(3,768)]),.base (.forbidden [(2,22),(3,72),(0,768)])]
private theorem ok2000 : sourceBatch canon pool i pins db 2000 t2000=true := by decide +kernel
theorem src2008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2008 := sourceExtend h (src2000 h) ok2000
private def t2008 : Array Src := #[.base (.forbidden [(2,22),(3,72),(1,768)]),.base (.forbidden [(3,22),(0,72),(1,768)]),.base (.forbidden [(3,22),(0,72),(2,768)]),.base (.forbidden [(3,22),(1,72),(0,768)]),.base (.forbidden [(3,22),(1,72),(2,768)]),.base (.forbidden [(3,22),(2,72),(0,768)]),.base (.forbidden [(1,22),(2,96),(0,129)]),.base (.forbidden [(1,22),(3,96),(0,129)])]
private theorem ok2008 : sourceBatch canon pool i pins db 2008 t2008=true := by decide +kernel
theorem src2016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2016 := sourceExtend h (src2008 h) ok2008
private def t2016 : Array Src := #[.base (.forbidden [(2,22),(1,96),(0,129)]),.base (.forbidden [(2,22),(3,96),(0,129)]),.base (.forbidden [(3,22),(1,96),(0,129)]),.base (.forbidden [(3,22),(2,96),(0,129)]),.base (.forbidden [(0,22),(1,96),(2,136)]),.base (.forbidden [(0,22),(2,96),(1,136)]),.base (.forbidden [(0,22),(2,96),(3,136)]),.base (.forbidden [(0,22),(3,96),(1,136)])]
private theorem ok2016 : sourceBatch canon pool i pins db 2016 t2016=true := by decide +kernel
theorem src2024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2024 := sourceExtend h (src2016 h) ok2016
private def t2024 : Array Src := #[.base (.forbidden [(0,22),(3,96),(2,136)]),.base (.forbidden [(1,22),(0,96),(2,136)]),.base (.forbidden [(1,22),(2,96),(0,136)]),.base (.forbidden [(1,22),(3,96),(0,136)]),.base (.forbidden [(2,22),(0,96),(1,136)]),.base (.forbidden [(2,22),(3,96),(0,136)]),.base (.forbidden [(2,22),(3,96),(1,136)]),.base (.forbidden [(3,22),(0,96),(1,136)])]
private theorem ok2024 : sourceBatch canon pool i pins db 2024 t2024=true := by decide +kernel
theorem src2032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2032 := sourceExtend h (src2024 h) ok2024
private def t2032 : Array Src := #[.base (.forbidden [(3,22),(0,96),(2,136)]),.base (.forbidden [(3,22),(1,96),(0,136)]),.base (.forbidden [(3,22),(1,96),(2,136)]),.base (.forbidden [(3,22),(2,96),(0,136)]),.base (.forbidden [(3,22),(2,96),(1,136)]),.base (.forbidden [(0,22),(1,96),(2,257)]),.base (.forbidden [(0,22),(1,96),(3,257)]),.base (.forbidden [(0,22),(3,96),(1,257)])]
private theorem ok2032 : sourceBatch canon pool i pins db 2032 t2032=true := by decide +kernel
theorem src2040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2040 := sourceExtend h (src2032 h) ok2032
private def t2040 : Array Src := #[.base (.forbidden [(1,22),(0,96),(2,257)]),.base (.forbidden [(1,22),(3,96),(2,257)]),.base (.forbidden [(2,22),(0,96),(3,257)]),.base (.forbidden [(3,22),(0,96),(1,257)]),.base (.forbidden [(0,22),(1,96),(2,264)]),.base (.forbidden [(0,22),(3,96),(2,264)]),.base (.forbidden [(1,22),(3,96),(0,264)]),.base (.forbidden [(1,22),(3,96),(2,264)])]
private theorem ok2040 : sourceBatch canon pool i pins db 2040 t2040=true := by decide +kernel
theorem src2048 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2048 := sourceExtend h (src2040 h) ok2040
end FiveSorted
