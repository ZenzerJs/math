import FiveSortedSrc43

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t2816 : Array Src := #[.base (.forbidden [(1,24),(0,132),(2,544)]),.base (.forbidden [(1,24),(0,132),(3,544)]),.base (.forbidden [(1,24),(2,132),(0,544)]),.base (.forbidden [(1,24),(2,132),(3,544)]),.base (.forbidden [(2,24),(0,132),(1,544)]),.base (.forbidden [(2,24),(0,132),(3,544)]),.base (.forbidden [(2,24),(1,132),(0,544)]),.base (.forbidden [(2,24),(1,132),(3,544)])]
private theorem ok2816 : sourceBatch canon pool i pins db 2816 t2816=true := by decide +kernel
theorem src2824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2824 := sourceExtend h (src2816 h) ok2816
private def t2824 : Array Src := #[.base (.forbidden [(3,24),(0,132),(1,544)]),.base (.forbidden [(3,24),(0,132),(2,544)]),.base (.forbidden [(3,24),(1,132),(0,544)]),.base (.forbidden [(3,24),(1,132),(2,544)]),.base (.forbidden [(3,24),(2,132),(0,544)]),.base (.forbidden [(3,24),(2,132),(1,544)]),.base (.forbidden [(0,24),(1,132),(2,768)]),.base (.forbidden [(0,24),(1,132),(3,768)])]
private theorem ok2824 : sourceBatch canon pool i pins db 2824 t2824=true := by decide +kernel
theorem src2832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2832 := sourceExtend h (src2824 h) ok2824
private def t2832 : Array Src := #[.base (.forbidden [(0,24),(2,132),(1,768)]),.base (.forbidden [(0,24),(2,132),(3,768)]),.base (.forbidden [(1,24),(0,132),(2,768)]),.base (.forbidden [(1,24),(0,132),(3,768)]),.base (.forbidden [(1,24),(2,132),(0,768)]),.base (.forbidden [(1,24),(2,132),(3,768)]),.base (.forbidden [(2,24),(0,132),(1,768)]),.base (.forbidden [(2,24),(0,132),(3,768)])]
private theorem ok2832 : sourceBatch canon pool i pins db 2832 t2832=true := by decide +kernel
theorem src2840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2840 := sourceExtend h (src2832 h) ok2832
private def t2840 : Array Src := #[.base (.forbidden [(2,24),(1,132),(0,768)]),.base (.forbidden [(2,24),(1,132),(3,768)]),.base (.forbidden [(3,24),(0,132),(1,768)]),.base (.forbidden [(3,24),(0,132),(2,768)]),.base (.forbidden [(3,24),(1,132),(0,768)]),.base (.forbidden [(3,24),(1,132),(2,768)]),.base (.forbidden [(3,24),(2,132),(0,768)]),.base (.forbidden [(3,24),(2,132),(1,768)])]
private theorem ok2840 : sourceBatch canon pool i pins db 2840 t2840=true := by decide +kernel
theorem src2848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2848 := sourceExtend h (src2840 h) ok2840
private def t2848 : Array Src := #[.base (.forbidden [(0,24),(1,160),(2,260)]),.base (.forbidden [(0,24),(1,160),(3,260)]),.base (.forbidden [(0,24),(2,160),(1,260)]),.base (.forbidden [(0,24),(2,160),(3,260)]),.base (.forbidden [(1,24),(2,160),(0,260)]),.base (.forbidden [(1,24),(2,160),(3,260)]),.base (.forbidden [(2,24),(0,160),(3,260)]),.base (.forbidden [(2,24),(1,160),(0,260)])]
private theorem ok2848 : sourceBatch canon pool i pins db 2848 t2848=true := by decide +kernel
theorem src2856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2856 := sourceExtend h (src2848 h) ok2848
private def t2856 : Array Src := #[.base (.forbidden [(2,24),(1,160),(3,260)]),.base (.forbidden [(2,24),(3,160),(0,260)]),.base (.forbidden [(3,24),(0,160),(1,260)]),.base (.forbidden [(3,24),(1,160),(0,260)]),.base (.forbidden [(3,24),(1,160),(2,260)]),.base (.forbidden [(3,24),(2,160),(0,260)]),.base (.forbidden [(3,24),(2,160),(1,260)]),.base (.forbidden [(0,24),(1,160),(2,516)])]
private theorem ok2856 : sourceBatch canon pool i pins db 2856 t2856=true := by decide +kernel
theorem src2864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2864 := sourceExtend h (src2856 h) ok2856
private def t2864 : Array Src := #[.base (.forbidden [(0,24),(1,160),(3,516)]),.base (.forbidden [(0,24),(2,160),(1,516)]),.base (.forbidden [(0,24),(2,160),(3,516)]),.base (.forbidden [(1,24),(2,160),(0,516)]),.base (.forbidden [(1,24),(2,160),(3,516)]),.base (.forbidden [(2,24),(0,160),(1,516)]),.base (.forbidden [(2,24),(1,160),(0,516)]),.base (.forbidden [(2,24),(1,160),(3,516)])]
private theorem ok2864 : sourceBatch canon pool i pins db 2864 t2864=true := by decide +kernel
theorem src2872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2872 := sourceExtend h (src2864 h) ok2864
private def t2872 : Array Src := #[.base (.forbidden [(2,24),(3,160),(1,516)]),.base (.forbidden [(3,24),(1,160),(0,516)]),.base (.forbidden [(3,24),(1,160),(2,516)]),.base (.forbidden [(3,24),(2,160),(0,516)]),.base (.forbidden [(3,24),(2,160),(1,516)]),.base (.forbidden [(0,24),(1,160),(2,768)]),.base (.forbidden [(0,24),(2,160),(1,768)]),.base (.forbidden [(0,24),(2,160),(3,768)])]
private theorem ok2872 : sourceBatch canon pool i pins db 2872 t2872=true := by decide +kernel
theorem src2880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 2880 := sourceExtend h (src2872 h) ok2872
end FiveSorted
