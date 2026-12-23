import FiveSortedSrc106

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6848 : Array Src := #[.base (.forbidden [(0,129),(1,288),(3,576)]),.base (.forbidden [(0,129),(2,288),(1,576)]),.base (.forbidden [(0,129),(2,288),(3,576)]),.base (.forbidden [(0,129),(3,288),(1,576)]),.base (.forbidden [(0,129),(3,288),(2,576)]),.base (.forbidden [(1,129),(0,288),(3,576)]),.base (.forbidden [(2,129),(1,288),(0,576)]),.base (.forbidden [(0,129),(1,320),(2,516)])]
private theorem ok6848 : sourceBatch canon pool i pins db 6848 t6848=true := by decide +kernel
theorem src6856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6856 := sourceExtend h (src6848 h) ok6848
private def t6856 : Array Src := #[.base (.forbidden [(0,129),(1,320),(3,516)]),.base (.forbidden [(0,129),(2,320),(1,516)]),.base (.forbidden [(0,129),(2,320),(3,516)]),.base (.forbidden [(0,129),(3,320),(1,516)]),.base (.forbidden [(0,129),(3,320),(2,516)]),.base (.forbidden [(1,129),(2,320),(0,516)]),.base (.forbidden [(0,129),(1,320),(2,520)]),.base (.forbidden [(0,129),(1,320),(3,520)])]
private theorem ok6856 : sourceBatch canon pool i pins db 6856 t6856=true := by decide +kernel
theorem src6864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6864 := sourceExtend h (src6856 h) ok6856
private def t6864 : Array Src := #[.base (.forbidden [(0,129),(2,320),(1,520)]),.base (.forbidden [(0,129),(2,320),(3,520)]),.base (.forbidden [(0,129),(3,320),(1,520)]),.base (.forbidden [(0,129),(3,320),(2,520)]),.base (.forbidden [(1,129),(2,320),(0,520)]),.base (.forbidden [(3,129),(2,320),(0,520)]),.base (.forbidden [(0,129),(1,320),(2,528)]),.base (.forbidden [(0,129),(1,320),(3,528)])]
private theorem ok6864 : sourceBatch canon pool i pins db 6864 t6864=true := by decide +kernel
theorem src6872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6872 := sourceExtend h (src6864 h) ok6864
private def t6872 : Array Src := #[.base (.forbidden [(0,129),(2,320),(1,528)]),.base (.forbidden [(0,129),(2,320),(3,528)]),.base (.forbidden [(0,129),(3,320),(1,528)]),.base (.forbidden [(0,129),(3,320),(2,528)]),.base (.forbidden [(0,129),(1,320),(2,544)]),.base (.forbidden [(0,129),(1,320),(3,544)]),.base (.forbidden [(0,129),(2,320),(1,544)]),.base (.forbidden [(0,129),(2,320),(3,544)])]
private theorem ok6872 : sourceBatch canon pool i pins db 6872 t6872=true := by decide +kernel
theorem src6880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6880 := sourceExtend h (src6872 h) ok6872
private def t6880 : Array Src := #[.base (.forbidden [(0,129),(3,320),(1,544)]),.base (.forbidden [(0,129),(3,320),(2,544)]),.base (.forbidden [(1,129),(2,320),(0,544)]),.base (.forbidden [(0,130),(1,260),(2,520)]),.base (.forbidden [(0,130),(1,260),(3,520)]),.base (.forbidden [(0,130),(2,260),(1,520)]),.base (.forbidden [(0,130),(2,260),(3,520)]),.base (.forbidden [(0,130),(3,260),(1,520)])]
private theorem ok6880 : sourceBatch canon pool i pins db 6880 t6880=true := by decide +kernel
theorem src6888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6888 := sourceExtend h (src6880 h) ok6880
private def t6888 : Array Src := #[.base (.forbidden [(0,130),(3,260),(2,520)]),.base (.forbidden [(1,130),(0,260),(2,520)]),.base (.forbidden [(1,130),(0,260),(3,520)]),.base (.forbidden [(1,130),(2,260),(0,520)]),.base (.forbidden [(1,130),(2,260),(3,520)]),.base (.forbidden [(1,130),(3,260),(0,520)]),.base (.forbidden [(1,130),(3,260),(2,520)]),.base (.forbidden [(0,130),(1,260),(2,576)])]
private theorem ok6888 : sourceBatch canon pool i pins db 6888 t6888=true := by decide +kernel
theorem src6896 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6896 := sourceExtend h (src6888 h) ok6888
private def t6896 : Array Src := #[.base (.forbidden [(0,130),(1,260),(3,576)]),.base (.forbidden [(0,130),(2,260),(1,576)]),.base (.forbidden [(0,130),(2,260),(3,576)]),.base (.forbidden [(0,130),(3,260),(1,576)]),.base (.forbidden [(0,130),(3,260),(2,576)]),.base (.forbidden [(1,130),(0,260),(2,576)]),.base (.forbidden [(1,130),(0,260),(3,576)]),.base (.forbidden [(1,130),(2,260),(0,576)])]
private theorem ok6896 : sourceBatch canon pool i pins db 6896 t6896=true := by decide +kernel
theorem src6904 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6904 := sourceExtend h (src6896 h) ok6896
private def t6904 : Array Src := #[.base (.forbidden [(1,130),(2,260),(3,576)]),.base (.forbidden [(1,130),(3,260),(0,576)]),.base (.forbidden [(1,130),(3,260),(2,576)]),.base (.forbidden [(0,130),(1,264),(2,516)]),.base (.forbidden [(0,130),(1,264),(3,516)]),.base (.forbidden [(0,130),(2,264),(1,516)]),.base (.forbidden [(0,130),(2,264),(3,516)]),.base (.forbidden [(0,130),(3,264),(1,516)])]
private theorem ok6904 : sourceBatch canon pool i pins db 6904 t6904=true := by decide +kernel
theorem src6912 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6912 := sourceExtend h (src6904 h) ok6904
end FiveSorted
