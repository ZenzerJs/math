import FiveSortedSrc38

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2496 : Array Src := #[.base (.forbidden [(0,22),(1,257),(3,640)]),.base (.forbidden [(0,22),(2,257),(3,640)]),.base (.forbidden [(1,22),(0,257),(3,640)]),.base (.forbidden [(1,22),(2,257),(3,640)]),.base (.forbidden [(2,22),(0,257),(3,640)]),.base (.forbidden [(2,22),(1,257),(3,640)]),.base (.forbidden [(0,22),(1,264),(3,513)]),.base (.forbidden [(0,22),(2,264),(1,513)])]
private theorem ok2496 : sourceBatch canon pool i pins db 2496 t2496=true := by decide +kernel
theorem src2504 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2504 := sourceExtend h (src2496 h) ok2496
private def t2504 : Array Src := #[.base (.forbidden [(0,22),(3,264),(1,513)]),.base (.forbidden [(0,22),(3,264),(2,513)]),.base (.forbidden [(1,22),(0,264),(3,513)]),.base (.forbidden [(1,22),(2,264),(3,513)]),.base (.forbidden [(2,22),(3,264),(0,513)]),.base (.forbidden [(2,22),(3,264),(1,513)]),.base (.forbidden [(3,22),(0,264),(2,513)]),.base (.forbidden [(3,22),(1,264),(0,513)])]
private theorem ok2504 : sourceBatch canon pool i pins db 2504 t2504=true := by decide +kernel
theorem src2512 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2512 := sourceExtend h (src2504 h) ok2504
private def t2512 : Array Src := #[.base (.forbidden [(3,22),(1,264),(2,513)]),.base (.forbidden [(3,22),(2,264),(0,513)]),.base (.forbidden [(1,22),(2,264),(0,544)]),.base (.forbidden [(1,22),(2,264),(3,544)]),.base (.forbidden [(1,22),(3,264),(2,544)]),.base (.forbidden [(2,22),(0,264),(1,544)]),.base (.forbidden [(2,22),(3,264),(1,544)]),.base (.forbidden [(3,22),(0,264),(1,544)])]
private theorem ok2512 : sourceBatch canon pool i pins db 2512 t2512=true := by decide +kernel
theorem src2520 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2520 := sourceExtend h (src2512 h) ok2512
private def t2520 : Array Src := #[.base (.forbidden [(3,22),(1,264),(2,544)]),.base (.forbidden [(3,22),(2,264),(0,544)]),.base (.forbidden [(3,22),(2,264),(1,544)]),.base (.forbidden [(0,22),(2,264),(3,576)]),.base (.forbidden [(0,22),(3,264),(2,576)]),.base (.forbidden [(1,22),(0,264),(2,576)]),.base (.forbidden [(1,22),(0,264),(3,576)]),.base (.forbidden [(1,22),(3,264),(0,576)])]
private theorem ok2520 : sourceBatch canon pool i pins db 2520 t2520=true := by decide +kernel
theorem src2528 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2528 := sourceExtend h (src2520 h) ok2520
private def t2528 : Array Src := #[.base (.forbidden [(1,22),(3,264),(2,576)]),.base (.forbidden [(2,22),(0,264),(1,576)]),.base (.forbidden [(2,22),(0,264),(3,576)]),.base (.forbidden [(2,22),(1,264),(3,576)]),.base (.forbidden [(2,22),(3,264),(0,576)]),.base (.forbidden [(2,22),(3,264),(1,576)]),.base (.forbidden [(3,22),(0,264),(1,576)]),.base (.forbidden [(3,22),(0,264),(2,576)])]
private theorem ok2528 : sourceBatch canon pool i pins db 2528 t2528=true := by decide +kernel
theorem src2536 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2536 := sourceExtend h (src2528 h) ok2528
private def t2536 : Array Src := #[.base (.forbidden [(3,22),(1,264),(0,576)]),.base (.forbidden [(3,22),(1,264),(2,576)]),.base (.forbidden [(3,22),(2,264),(0,576)]),.base (.forbidden [(3,22),(2,264),(1,576)]),.base (.forbidden [(0,22),(1,264),(3,640)]),.base (.forbidden [(0,22),(2,264),(3,640)]),.base (.forbidden [(1,22),(0,264),(3,640)]),.base (.forbidden [(1,22),(2,264),(3,640)])]
private theorem ok2536 : sourceBatch canon pool i pins db 2536 t2536=true := by decide +kernel
theorem src2544 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2544 := sourceExtend h (src2536 h) ok2536
private def t2544 : Array Src := #[.base (.forbidden [(2,22),(0,264),(3,640)]),.base (.forbidden [(2,22),(1,264),(3,640)]),.base (.forbidden [(0,22),(1,288),(3,513)]),.base (.forbidden [(0,22),(3,288),(2,513)]),.base (.forbidden [(2,22),(0,288),(3,513)]),.base (.forbidden [(2,22),(3,288),(0,513)]),.base (.forbidden [(3,22),(0,288),(1,513)]),.base (.forbidden [(3,22),(0,288),(2,513)])]
private theorem ok2544 : sourceBatch canon pool i pins db 2544 t2544=true := by decide +kernel
theorem src2552 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2552 := sourceExtend h (src2544 h) ok2544
private def t2552 : Array Src := #[.base (.forbidden [(3,22),(1,288),(0,513)]),.base (.forbidden [(1,22),(0,288),(2,520)]),.base (.forbidden [(1,22),(2,288),(0,520)]),.base (.forbidden [(2,22),(0,288),(1,520)]),.base (.forbidden [(2,22),(3,288),(0,520)]),.base (.forbidden [(2,22),(3,288),(1,520)]),.base (.forbidden [(3,22),(0,288),(1,520)]),.base (.forbidden [(3,22),(1,288),(0,520)])]
private theorem ok2552 : sourceBatch canon pool i pins db 2552 t2552=true := by decide +kernel
theorem src2560 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2560 := sourceExtend h (src2552 h) ok2552
end FiveSorted
