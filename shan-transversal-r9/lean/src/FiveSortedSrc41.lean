import FiveSortedSrc40

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2624 : Array Src := #[.base (.forbidden [(1,22),(2,320),(3,640)]),.base (.forbidden [(2,22),(0,320),(3,640)]),.base (.forbidden [(2,22),(1,320),(3,640)]),.base (.forbidden [(0,22),(2,384),(1,513)]),.base (.forbidden [(0,22),(3,384),(1,513)]),.base (.forbidden [(0,22),(3,384),(2,513)]),.base (.forbidden [(1,22),(2,384),(0,513)]),.base (.forbidden [(1,22),(2,384),(3,513)])]
private theorem ok2624 : sourceBatch canon pool i pins db 2624 t2624=true := by decide +kernel
theorem src2632 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2632 := sourceExtend h (src2624 h) ok2624
private def t2632 : Array Src := #[.base (.forbidden [(1,22),(3,384),(0,513)]),.base (.forbidden [(1,22),(3,384),(2,513)]),.base (.forbidden [(2,22),(3,384),(0,513)]),.base (.forbidden [(2,22),(3,384),(1,513)]),.base (.forbidden [(3,22),(2,384),(0,513)]),.base (.forbidden [(3,22),(2,384),(1,513)]),.base (.forbidden [(0,22),(2,384),(1,520)]),.base (.forbidden [(0,22),(3,384),(1,520)])]
private theorem ok2632 : sourceBatch canon pool i pins db 2632 t2632=true := by decide +kernel
theorem src2640 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2640 := sourceExtend h (src2632 h) ok2632
private def t2640 : Array Src := #[.base (.forbidden [(0,22),(3,384),(2,520)]),.base (.forbidden [(1,22),(2,384),(0,520)]),.base (.forbidden [(1,22),(3,384),(0,520)]),.base (.forbidden [(1,22),(3,384),(2,520)]),.base (.forbidden [(2,22),(3,384),(0,520)]),.base (.forbidden [(2,22),(3,384),(1,520)]),.base (.forbidden [(3,22),(2,384),(0,520)]),.base (.forbidden [(3,22),(2,384),(1,520)])]
private theorem ok2640 : sourceBatch canon pool i pins db 2640 t2640=true := by decide +kernel
theorem src2648 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2648 := sourceExtend h (src2640 h) ok2640
private def t2648 : Array Src := #[.base (.forbidden [(0,22),(2,384),(1,544)]),.base (.forbidden [(0,22),(3,384),(1,544)]),.base (.forbidden [(0,22),(3,384),(2,544)]),.base (.forbidden [(1,22),(2,384),(0,544)]),.base (.forbidden [(1,22),(3,384),(0,544)]),.base (.forbidden [(1,22),(3,384),(2,544)]),.base (.forbidden [(2,22),(3,384),(0,544)]),.base (.forbidden [(2,22),(3,384),(1,544)])]
private theorem ok2648 : sourceBatch canon pool i pins db 2648 t2648=true := by decide +kernel
theorem src2656 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2656 := sourceExtend h (src2648 h) ok2648
private def t2656 : Array Src := #[.base (.forbidden [(3,22),(2,384),(0,544)]),.base (.forbidden [(3,22),(2,384),(1,544)]),.base (.forbidden [(0,22),(2,384),(1,576)]),.base (.forbidden [(0,22),(3,384),(1,576)]),.base (.forbidden [(0,22),(3,384),(2,576)]),.base (.forbidden [(1,22),(2,384),(0,576)]),.base (.forbidden [(1,22),(2,384),(3,576)]),.base (.forbidden [(1,22),(3,384),(0,576)])]
private theorem ok2656 : sourceBatch canon pool i pins db 2656 t2656=true := by decide +kernel
theorem src2664 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2664 := sourceExtend h (src2656 h) ok2656
private def t2664 : Array Src := #[.base (.forbidden [(1,22),(3,384),(2,576)]),.base (.forbidden [(2,22),(3,384),(0,576)]),.base (.forbidden [(2,22),(3,384),(1,576)]),.base (.forbidden [(3,22),(2,384),(0,576)]),.base (.forbidden [(3,22),(2,384),(1,576)]),.base (.forbidden [(0,24),(1,36),(2,384)]),.base (.forbidden [(0,24),(1,36),(3,384)]),.base (.forbidden [(0,24),(2,36),(3,384)])]
private theorem ok2664 : sourceBatch canon pool i pins db 2664 t2664=true := by decide +kernel
theorem src2672 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2672 := sourceExtend h (src2664 h) ok2664
private def t2672 : Array Src := #[.base (.forbidden [(0,24),(3,36),(2,384)]),.base (.forbidden [(1,24),(0,36),(2,384)]),.base (.forbidden [(1,24),(0,36),(3,384)]),.base (.forbidden [(1,24),(2,36),(3,384)]),.base (.forbidden [(1,24),(3,36),(2,384)]),.base (.forbidden [(2,24),(0,36),(3,384)]),.base (.forbidden [(2,24),(1,36),(3,384)]),.base (.forbidden [(3,24),(0,36),(2,384)])]
private theorem ok2672 : sourceBatch canon pool i pins db 2672 t2672=true := by decide +kernel
theorem src2680 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2680 := sourceExtend h (src2672 h) ok2672
private def t2680 : Array Src := #[.base (.forbidden [(3,24),(1,36),(2,384)]),.base (.forbidden [(0,24),(1,36),(3,640)]),.base (.forbidden [(0,24),(2,36),(3,640)]),.base (.forbidden [(1,24),(0,36),(3,640)]),.base (.forbidden [(1,24),(2,36),(3,640)]),.base (.forbidden [(2,24),(0,36),(3,640)]),.base (.forbidden [(2,24),(1,36),(3,640)]),.base (.forbidden [(0,24),(1,36),(2,768)])]
private theorem ok2680 : sourceBatch canon pool i pins db 2680 t2680=true := by decide +kernel
theorem src2688 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2688 := sourceExtend h (src2680 h) ok2680
end FiveSorted
