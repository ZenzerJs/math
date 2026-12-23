import FiveSortedSrc122

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t7872 : Array Src := #[.base (.forbidden [(2,144),(3,260),(0,544)]),.base (.forbidden [(2,144),(3,260),(1,544)]),.base (.forbidden [(3,144),(0,260),(2,544)]),.base (.forbidden [(3,144),(1,260),(0,544)]),.base (.forbidden [(3,144),(1,260),(2,544)]),.base (.forbidden [(3,144),(2,260),(0,544)]),.base (.forbidden [(3,144),(2,260),(1,544)]),.base (.forbidden [(0,144),(1,260),(2,576)])]
private theorem ok7872 : sourceBatch canon pool i pins db 7872 t7872=true := by decide +kernel
theorem src7880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7880 := sourceExtend h (src7872 h) ok7872
private def t7880 : Array Src := #[.base (.forbidden [(0,144),(1,260),(3,576)]),.base (.forbidden [(0,144),(2,260),(1,576)]),.base (.forbidden [(0,144),(2,260),(3,576)]),.base (.forbidden [(0,144),(3,260),(1,576)]),.base (.forbidden [(0,144),(3,260),(2,576)]),.base (.forbidden [(1,144),(0,260),(2,576)]),.base (.forbidden [(1,144),(0,260),(3,576)]),.base (.forbidden [(1,144),(2,260),(0,576)])]
private theorem ok7880 : sourceBatch canon pool i pins db 7880 t7880=true := by decide +kernel
theorem src7888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7888 := sourceExtend h (src7880 h) ok7880
private def t7888 : Array Src := #[.base (.forbidden [(1,144),(2,260),(3,576)]),.base (.forbidden [(1,144),(3,260),(0,576)]),.base (.forbidden [(1,144),(3,260),(2,576)]),.base (.forbidden [(2,144),(0,260),(1,576)]),.base (.forbidden [(2,144),(0,260),(3,576)]),.base (.forbidden [(2,144),(1,260),(0,576)]),.base (.forbidden [(2,144),(1,260),(3,576)]),.base (.forbidden [(2,144),(3,260),(0,576)])]
private theorem ok7888 : sourceBatch canon pool i pins db 7888 t7888=true := by decide +kernel
theorem src7896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7896 := sourceExtend h (src7888 h) ok7888
private def t7896 : Array Src := #[.base (.forbidden [(2,144),(3,260),(1,576)]),.base (.forbidden [(3,144),(0,260),(1,576)]),.base (.forbidden [(3,144),(0,260),(2,576)]),.base (.forbidden [(3,144),(2,260),(0,576)]),.base (.forbidden [(0,144),(1,264),(2,516)]),.base (.forbidden [(0,144),(2,264),(1,516)]),.base (.forbidden [(0,144),(3,264),(1,516)]),.base (.forbidden [(1,144),(0,264),(2,516)])]
private theorem ok7896 : sourceBatch canon pool i pins db 7896 t7896=true := by decide +kernel
theorem src7904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7904 := sourceExtend h (src7896 h) ok7896
private def t7904 : Array Src := #[.base (.forbidden [(1,144),(2,264),(0,516)]),.base (.forbidden [(1,144),(2,264),(3,516)]),.base (.forbidden [(1,144),(3,264),(0,516)]),.base (.forbidden [(1,144),(3,264),(2,516)]),.base (.forbidden [(2,144),(0,264),(1,516)]),.base (.forbidden [(2,144),(0,264),(3,516)]),.base (.forbidden [(2,144),(1,264),(0,516)]),.base (.forbidden [(2,144),(1,264),(3,516)])]
private theorem ok7904 : sourceBatch canon pool i pins db 7904 t7904=true := by decide +kernel
theorem src7912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7912 := sourceExtend h (src7904 h) ok7904
private def t7912 : Array Src := #[.base (.forbidden [(2,144),(3,264),(0,516)]),.base (.forbidden [(2,144),(3,264),(1,516)]),.base (.forbidden [(3,144),(0,264),(2,516)]),.base (.forbidden [(3,144),(1,264),(2,516)]),.base (.forbidden [(3,144),(2,264),(1,516)]),.base (.forbidden [(0,144),(1,264),(2,544)]),.base (.forbidden [(0,144),(2,264),(3,544)]),.base (.forbidden [(0,144),(3,264),(1,544)])]
private theorem ok7912 : sourceBatch canon pool i pins db 7912 t7912=true := by decide +kernel
theorem src7920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7920 := sourceExtend h (src7912 h) ok7912
private def t7920 : Array Src := #[.base (.forbidden [(0,144),(3,264),(2,544)]),.base (.forbidden [(1,144),(0,264),(2,544)]),.base (.forbidden [(1,144),(0,264),(3,544)]),.base (.forbidden [(1,144),(2,264),(0,544)]),.base (.forbidden [(1,144),(2,264),(3,544)]),.base (.forbidden [(1,144),(3,264),(0,544)]),.base (.forbidden [(1,144),(3,264),(2,544)]),.base (.forbidden [(2,144),(0,264),(1,544)])]
private theorem ok7920 : sourceBatch canon pool i pins db 7920 t7920=true := by decide +kernel
theorem src7928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7928 := sourceExtend h (src7920 h) ok7920
private def t7928 : Array Src := #[.base (.forbidden [(2,144),(0,264),(3,544)]),.base (.forbidden [(2,144),(1,264),(0,544)]),.base (.forbidden [(2,144),(1,264),(3,544)]),.base (.forbidden [(2,144),(3,264),(0,544)]),.base (.forbidden [(2,144),(3,264),(1,544)]),.base (.forbidden [(3,144),(0,264),(1,544)]),.base (.forbidden [(3,144),(0,264),(2,544)]),.base (.forbidden [(3,144),(1,264),(0,544)])]
private theorem ok7928 : sourceBatch canon pool i pins db 7928 t7928=true := by decide +kernel
theorem src7936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7936 := sourceExtend h (src7928 h) ok7928
end FiveSorted
