import FiveSortedSrc37

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2432 : Array Src := #[.base (.forbidden [(2,22),(1,192),(0,520)]),.base (.forbidden [(2,22),(3,192),(0,520)]),.base (.forbidden [(2,22),(3,192),(1,520)]),.base (.forbidden [(3,22),(1,192),(0,520)]),.base (.forbidden [(3,22),(1,192),(2,520)]),.base (.forbidden [(3,22),(2,192),(0,520)]),.base (.forbidden [(3,22),(2,192),(1,520)]),.base (.forbidden [(0,22),(1,192),(2,544)])]
private theorem ok2432 : sourceBatch canon pool i pins db 2432 t2432=true := by decide +kernel
theorem src2440 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2440 := sourceExtend h (src2432 h) ok2432
private def t2440 : Array Src := #[.base (.forbidden [(0,22),(2,192),(1,544)]),.base (.forbidden [(0,22),(2,192),(3,544)]),.base (.forbidden [(0,22),(3,192),(1,544)]),.base (.forbidden [(0,22),(3,192),(2,544)]),.base (.forbidden [(1,22),(2,192),(0,544)]),.base (.forbidden [(1,22),(2,192),(3,544)]),.base (.forbidden [(1,22),(3,192),(0,544)]),.base (.forbidden [(1,22),(3,192),(2,544)])]
private theorem ok2440 : sourceBatch canon pool i pins db 2440 t2440=true := by decide +kernel
theorem src2448 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2448 := sourceExtend h (src2440 h) ok2440
private def t2448 : Array Src := #[.base (.forbidden [(2,22),(3,192),(0,544)]),.base (.forbidden [(2,22),(3,192),(1,544)]),.base (.forbidden [(3,22),(1,192),(2,544)]),.base (.forbidden [(3,22),(2,192),(0,544)]),.base (.forbidden [(3,22),(2,192),(1,544)]),.base (.forbidden [(0,22),(2,192),(1,768)]),.base (.forbidden [(0,22),(3,192),(1,768)]),.base (.forbidden [(0,22),(3,192),(2,768)])]
private theorem ok2448 : sourceBatch canon pool i pins db 2448 t2448=true := by decide +kernel
theorem src2456 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2456 := sourceExtend h (src2448 h) ok2448
private def t2456 : Array Src := #[.base (.forbidden [(1,22),(2,192),(0,768)]),.base (.forbidden [(1,22),(3,192),(0,768)]),.base (.forbidden [(1,22),(3,192),(2,768)]),.base (.forbidden [(2,22),(1,192),(0,768)]),.base (.forbidden [(2,22),(3,192),(0,768)]),.base (.forbidden [(2,22),(3,192),(1,768)]),.base (.forbidden [(3,22),(1,192),(0,768)]),.base (.forbidden [(3,22),(2,192),(0,768)])]
private theorem ok2456 : sourceBatch canon pool i pins db 2456 t2456=true := by decide +kernel
theorem src2464 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2464 := sourceExtend h (src2456 h) ok2456
private def t2464 : Array Src := #[.base (.forbidden [(3,22),(2,192),(1,768)]),.base (.forbidden [(0,22),(2,257),(1,520)]),.base (.forbidden [(0,22),(2,257),(3,520)]),.base (.forbidden [(0,22),(3,257),(1,520)]),.base (.forbidden [(0,22),(3,257),(2,520)]),.base (.forbidden [(1,22),(0,257),(2,520)]),.base (.forbidden [(1,22),(3,257),(2,520)]),.base (.forbidden [(2,22),(0,257),(1,520)])]
private theorem ok2464 : sourceBatch canon pool i pins db 2464 t2464=true := by decide +kernel
theorem src2472 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2472 := sourceExtend h (src2464 h) ok2464
private def t2472 : Array Src := #[.base (.forbidden [(2,22),(3,257),(0,520)]),.base (.forbidden [(3,22),(0,257),(2,520)]),.base (.forbidden [(3,22),(1,257),(0,520)]),.base (.forbidden [(0,22),(1,257),(2,544)]),.base (.forbidden [(0,22),(3,257),(1,544)]),.base (.forbidden [(1,22),(3,257),(2,544)]),.base (.forbidden [(2,22),(3,257),(0,544)]),.base (.forbidden [(3,22),(0,257),(2,544)])]
private theorem ok2472 : sourceBatch canon pool i pins db 2472 t2472=true := by decide +kernel
theorem src2480 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2480 := sourceExtend h (src2472 h) ok2472
private def t2480 : Array Src := #[.base (.forbidden [(3,22),(2,257),(0,544)]),.base (.forbidden [(0,22),(1,257),(2,576)]),.base (.forbidden [(0,22),(2,257),(1,576)]),.base (.forbidden [(0,22),(2,257),(3,576)]),.base (.forbidden [(0,22),(3,257),(2,576)]),.base (.forbidden [(1,22),(0,257),(2,576)]),.base (.forbidden [(1,22),(2,257),(3,576)]),.base (.forbidden [(1,22),(3,257),(2,576)])]
private theorem ok2480 : sourceBatch canon pool i pins db 2480 t2480=true := by decide +kernel
theorem src2488 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2488 := sourceExtend h (src2480 h) ok2480
private def t2488 : Array Src := #[.base (.forbidden [(2,22),(1,257),(3,576)]),.base (.forbidden [(2,22),(3,257),(0,576)]),.base (.forbidden [(2,22),(3,257),(1,576)]),.base (.forbidden [(3,22),(0,257),(2,576)]),.base (.forbidden [(3,22),(1,257),(0,576)]),.base (.forbidden [(3,22),(1,257),(2,576)]),.base (.forbidden [(3,22),(2,257),(0,576)]),.base (.forbidden [(3,22),(2,257),(1,576)])]
private theorem ok2488 : sourceBatch canon pool i pins db 2488 t2488=true := by decide +kernel
theorem src2496 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2496 := sourceExtend h (src2488 h) ok2488
end FiveSorted
