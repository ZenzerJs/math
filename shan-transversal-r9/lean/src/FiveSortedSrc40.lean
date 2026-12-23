import FiveSortedSrc39

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2560 : Array Src := #[.base (.forbidden [(3,22),(1,288),(2,520)]),.base (.forbidden [(0,22),(1,288),(2,576)]),.base (.forbidden [(0,22),(1,288),(3,576)]),.base (.forbidden [(0,22),(3,288),(2,576)]),.base (.forbidden [(1,22),(0,288),(3,576)]),.base (.forbidden [(1,22),(2,288),(0,576)]),.base (.forbidden [(1,22),(3,288),(0,576)]),.base (.forbidden [(2,22),(0,288),(3,576)])]
private theorem ok2560 : sourceBatch canon pool i pins db 2560 t2560=true := by decide +kernel
theorem src2568 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2568 := sourceExtend h (src2560 h) ok2560
private def t2568 : Array Src := #[.base (.forbidden [(2,22),(1,288),(3,576)]),.base (.forbidden [(2,22),(3,288),(0,576)]),.base (.forbidden [(2,22),(3,288),(1,576)]),.base (.forbidden [(3,22),(0,288),(2,576)]),.base (.forbidden [(3,22),(1,288),(0,576)]),.base (.forbidden [(3,22),(1,288),(2,576)]),.base (.forbidden [(3,22),(2,288),(0,576)]),.base (.forbidden [(0,22),(1,288),(3,640)])]
private theorem ok2568 : sourceBatch canon pool i pins db 2568 t2568=true := by decide +kernel
theorem src2576 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2576 := sourceExtend h (src2568 h) ok2568
private def t2576 : Array Src := #[.base (.forbidden [(0,22),(2,288),(3,640)]),.base (.forbidden [(1,22),(0,288),(3,640)]),.base (.forbidden [(1,22),(2,288),(3,640)]),.base (.forbidden [(2,22),(0,288),(3,640)]),.base (.forbidden [(2,22),(1,288),(3,640)]),.base (.forbidden [(0,22),(1,320),(2,513)]),.base (.forbidden [(0,22),(2,320),(1,513)]),.base (.forbidden [(0,22),(2,320),(3,513)])]
private theorem ok2576 : sourceBatch canon pool i pins db 2576 t2576=true := by decide +kernel
theorem src2584 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2584 := sourceExtend h (src2576 h) ok2576
private def t2584 : Array Src := #[.base (.forbidden [(0,22),(3,320),(2,513)]),.base (.forbidden [(1,22),(0,320),(3,513)]),.base (.forbidden [(1,22),(3,320),(0,513)]),.base (.forbidden [(1,22),(3,320),(2,513)]),.base (.forbidden [(2,22),(0,320),(3,513)]),.base (.forbidden [(2,22),(1,320),(3,513)]),.base (.forbidden [(2,22),(3,320),(0,513)]),.base (.forbidden [(2,22),(3,320),(1,513)])]
private theorem ok2584 : sourceBatch canon pool i pins db 2584 t2584=true := by decide +kernel
theorem src2592 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2592 := sourceExtend h (src2584 h) ok2584
private def t2592 : Array Src := #[.base (.forbidden [(3,22),(0,320),(2,513)]),.base (.forbidden [(3,22),(1,320),(2,513)]),.base (.forbidden [(0,22),(1,320),(2,520)]),.base (.forbidden [(0,22),(3,320),(2,520)]),.base (.forbidden [(1,22),(0,320),(2,520)]),.base (.forbidden [(1,22),(0,320),(3,520)]),.base (.forbidden [(1,22),(3,320),(0,520)]),.base (.forbidden [(1,22),(3,320),(2,520)])]
private theorem ok2592 : sourceBatch canon pool i pins db 2592 t2592=true := by decide +kernel
theorem src2600 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2600 := sourceExtend h (src2592 h) ok2592
private def t2600 : Array Src := #[.base (.forbidden [(2,22),(0,320),(3,520)]),.base (.forbidden [(2,22),(3,320),(0,520)]),.base (.forbidden [(2,22),(3,320),(1,520)]),.base (.forbidden [(3,22),(0,320),(1,520)]),.base (.forbidden [(3,22),(0,320),(2,520)]),.base (.forbidden [(3,22),(1,320),(0,520)]),.base (.forbidden [(3,22),(2,320),(1,520)]),.base (.forbidden [(0,22),(1,320),(3,544)])]
private theorem ok2600 : sourceBatch canon pool i pins db 2600 t2600=true := by decide +kernel
theorem src2608 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2608 := sourceExtend h (src2600 h) ok2600
private def t2608 : Array Src := #[.base (.forbidden [(1,22),(0,320),(2,544)]),.base (.forbidden [(1,22),(3,320),(0,544)]),.base (.forbidden [(1,22),(3,320),(2,544)]),.base (.forbidden [(2,22),(0,320),(3,544)]),.base (.forbidden [(2,22),(1,320),(3,544)]),.base (.forbidden [(2,22),(3,320),(0,544)]),.base (.forbidden [(2,22),(3,320),(1,544)]),.base (.forbidden [(3,22),(0,320),(1,544)])]
private theorem ok2608 : sourceBatch canon pool i pins db 2608 t2608=true := by decide +kernel
theorem src2616 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2616 := sourceExtend h (src2608 h) ok2608
private def t2616 : Array Src := #[.base (.forbidden [(3,22),(0,320),(2,544)]),.base (.forbidden [(3,22),(1,320),(0,544)]),.base (.forbidden [(3,22),(1,320),(2,544)]),.base (.forbidden [(3,22),(2,320),(0,544)]),.base (.forbidden [(3,22),(2,320),(1,544)]),.base (.forbidden [(0,22),(1,320),(3,640)]),.base (.forbidden [(0,22),(2,320),(3,640)]),.base (.forbidden [(1,22),(0,320),(3,640)])]
private theorem ok2616 : sourceBatch canon pool i pins db 2616 t2616=true := by decide +kernel
theorem src2624 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2624 := sourceExtend h (src2616 h) ok2616
end FiveSorted
