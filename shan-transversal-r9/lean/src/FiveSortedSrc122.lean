import FiveSortedSrc121

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7808 : Array Src := #[.base (.forbidden [(2,144),(3,258),(0,576)]),.base (.forbidden [(2,144),(3,258),(1,576)]),.base (.forbidden [(3,144),(0,258),(1,576)]),.base (.forbidden [(3,144),(0,258),(2,576)]),.base (.forbidden [(3,144),(1,258),(2,576)]),.base (.forbidden [(3,144),(2,258),(0,576)]),.base (.forbidden [(3,144),(2,258),(1,576)]),.base (.forbidden [(0,144),(1,260),(2,513)])]
private theorem ok7808 : sourceBatch canon pool i pins db 7808 t7808=true := by decide +kernel
theorem src7816 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7816 := sourceExtend h (src7808 h) ok7808
private def t7816 : Array Src := #[.base (.forbidden [(0,144),(2,260),(1,513)]),.base (.forbidden [(0,144),(2,260),(3,513)]),.base (.forbidden [(0,144),(3,260),(1,513)]),.base (.forbidden [(0,144),(3,260),(2,513)]),.base (.forbidden [(1,144),(0,260),(2,513)]),.base (.forbidden [(1,144),(0,260),(3,513)]),.base (.forbidden [(1,144),(2,260),(0,513)]),.base (.forbidden [(1,144),(2,260),(3,513)])]
private theorem ok7816 : sourceBatch canon pool i pins db 7816 t7816=true := by decide +kernel
theorem src7824 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7824 := sourceExtend h (src7816 h) ok7816
private def t7824 : Array Src := #[.base (.forbidden [(1,144),(3,260),(0,513)]),.base (.forbidden [(1,144),(3,260),(2,513)]),.base (.forbidden [(2,144),(0,260),(1,513)]),.base (.forbidden [(2,144),(0,260),(3,513)]),.base (.forbidden [(2,144),(1,260),(0,513)]),.base (.forbidden [(2,144),(1,260),(3,513)]),.base (.forbidden [(2,144),(3,260),(0,513)]),.base (.forbidden [(2,144),(3,260),(1,513)])]
private theorem ok7824 : sourceBatch canon pool i pins db 7824 t7824=true := by decide +kernel
theorem src7832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7832 := sourceExtend h (src7824 h) ok7824
private def t7832 : Array Src := #[.base (.forbidden [(3,144),(0,260),(1,513)]),.base (.forbidden [(3,144),(0,260),(2,513)]),.base (.forbidden [(3,144),(1,260),(2,513)]),.base (.forbidden [(3,144),(2,260),(1,513)]),.base (.forbidden [(0,144),(1,260),(2,520)]),.base (.forbidden [(0,144),(2,260),(1,520)]),.base (.forbidden [(0,144),(3,260),(1,520)]),.base (.forbidden [(0,144),(3,260),(2,520)])]
private theorem ok7832 : sourceBatch canon pool i pins db 7832 t7832=true := by decide +kernel
theorem src7840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7840 := sourceExtend h (src7832 h) ok7832
private def t7840 : Array Src := #[.base (.forbidden [(1,144),(0,260),(2,520)]),.base (.forbidden [(1,144),(0,260),(3,520)]),.base (.forbidden [(1,144),(2,260),(0,520)]),.base (.forbidden [(1,144),(2,260),(3,520)]),.base (.forbidden [(1,144),(3,260),(0,520)]),.base (.forbidden [(1,144),(3,260),(2,520)]),.base (.forbidden [(2,144),(0,260),(1,520)]),.base (.forbidden [(2,144),(0,260),(3,520)])]
private theorem ok7840 : sourceBatch canon pool i pins db 7840 t7840=true := by decide +kernel
theorem src7848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7848 := sourceExtend h (src7840 h) ok7840
private def t7848 : Array Src := #[.base (.forbidden [(2,144),(1,260),(0,520)]),.base (.forbidden [(2,144),(1,260),(3,520)]),.base (.forbidden [(2,144),(3,260),(0,520)]),.base (.forbidden [(2,144),(3,260),(1,520)]),.base (.forbidden [(3,144),(0,260),(1,520)]),.base (.forbidden [(3,144),(1,260),(0,520)]),.base (.forbidden [(3,144),(1,260),(2,520)]),.base (.forbidden [(3,144),(2,260),(0,520)])]
private theorem ok7848 : sourceBatch canon pool i pins db 7848 t7848=true := by decide +kernel
theorem src7856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7856 := sourceExtend h (src7848 h) ok7848
private def t7856 : Array Src := #[.base (.forbidden [(3,144),(2,260),(1,520)]),.base (.forbidden [(0,144),(1,260),(2,544)]),.base (.forbidden [(0,144),(1,260),(3,544)]),.base (.forbidden [(0,144),(2,260),(1,544)]),.base (.forbidden [(0,144),(2,260),(3,544)]),.base (.forbidden [(0,144),(3,260),(2,544)]),.base (.forbidden [(1,144),(0,260),(2,544)]),.base (.forbidden [(1,144),(0,260),(3,544)])]
private theorem ok7856 : sourceBatch canon pool i pins db 7856 t7856=true := by decide +kernel
theorem src7864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7864 := sourceExtend h (src7856 h) ok7856
private def t7864 : Array Src := #[.base (.forbidden [(1,144),(2,260),(0,544)]),.base (.forbidden [(1,144),(2,260),(3,544)]),.base (.forbidden [(1,144),(3,260),(0,544)]),.base (.forbidden [(1,144),(3,260),(2,544)]),.base (.forbidden [(2,144),(0,260),(1,544)]),.base (.forbidden [(2,144),(0,260),(3,544)]),.base (.forbidden [(2,144),(1,260),(0,544)]),.base (.forbidden [(2,144),(1,260),(3,544)])]
private theorem ok7864 : sourceBatch canon pool i pins db 7864 t7864=true := by decide +kernel
theorem src7872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7872 := sourceExtend h (src7864 h) ok7864
end FiveSorted
