import FiveSortedSrc107

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6912 : Array Src := #[.base (.forbidden [(0,130),(3,264),(2,516)]),.base (.forbidden [(1,130),(0,264),(2,516)]),.base (.forbidden [(1,130),(0,264),(3,516)]),.base (.forbidden [(1,130),(2,264),(0,516)]),.base (.forbidden [(1,130),(2,264),(3,516)]),.base (.forbidden [(1,130),(3,264),(0,516)]),.base (.forbidden [(1,130),(3,264),(2,516)]),.base (.forbidden [(0,130),(1,264),(2,576)])]
private theorem ok6912 : sourceBatch canon pool i pins db 6912 t6912=true := by decide +kernel
theorem src6920 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6920 := sourceExtend h (src6912 h) ok6912
private def t6920 : Array Src := #[.base (.forbidden [(0,130),(1,264),(3,576)]),.base (.forbidden [(0,130),(2,264),(1,576)]),.base (.forbidden [(0,130),(2,264),(3,576)]),.base (.forbidden [(0,130),(3,264),(1,576)]),.base (.forbidden [(0,130),(3,264),(2,576)]),.base (.forbidden [(1,130),(0,264),(2,576)]),.base (.forbidden [(1,130),(0,264),(3,576)]),.base (.forbidden [(1,130),(2,264),(0,576)])]
private theorem ok6920 : sourceBatch canon pool i pins db 6920 t6920=true := by decide +kernel
theorem src6928 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6928 := sourceExtend h (src6920 h) ok6920
private def t6928 : Array Src := #[.base (.forbidden [(1,130),(2,264),(3,576)]),.base (.forbidden [(1,130),(3,264),(0,576)]),.base (.forbidden [(1,130),(3,264),(2,576)]),.base (.forbidden [(2,130),(0,264),(1,576)]),.base (.forbidden [(0,130),(1,272),(2,544)]),.base (.forbidden [(0,130),(1,272),(3,544)]),.base (.forbidden [(0,130),(2,272),(1,544)]),.base (.forbidden [(0,130),(2,272),(3,544)])]
private theorem ok6928 : sourceBatch canon pool i pins db 6928 t6928=true := by decide +kernel
theorem src6936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6936 := sourceExtend h (src6928 h) ok6928
private def t6936 : Array Src := #[.base (.forbidden [(0,130),(3,272),(1,544)]),.base (.forbidden [(0,130),(3,272),(2,544)]),.base (.forbidden [(1,130),(0,272),(2,544)]),.base (.forbidden [(1,130),(0,272),(3,544)]),.base (.forbidden [(1,130),(2,272),(0,544)]),.base (.forbidden [(1,130),(2,272),(3,544)]),.base (.forbidden [(1,130),(3,272),(0,544)]),.base (.forbidden [(1,130),(3,272),(2,544)])]
private theorem ok6936 : sourceBatch canon pool i pins db 6936 t6936=true := by decide +kernel
theorem src6944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6944 := sourceExtend h (src6936 h) ok6936
private def t6944 : Array Src := #[.base (.forbidden [(0,130),(1,272),(2,576)]),.base (.forbidden [(0,130),(1,272),(3,576)]),.base (.forbidden [(0,130),(2,272),(1,576)]),.base (.forbidden [(0,130),(2,272),(3,576)]),.base (.forbidden [(0,130),(3,272),(1,576)]),.base (.forbidden [(0,130),(3,272),(2,576)]),.base (.forbidden [(1,130),(0,272),(2,576)]),.base (.forbidden [(1,130),(0,272),(3,576)])]
private theorem ok6944 : sourceBatch canon pool i pins db 6944 t6944=true := by decide +kernel
theorem src6952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6952 := sourceExtend h (src6944 h) ok6944
private def t6952 : Array Src := #[.base (.forbidden [(1,130),(2,272),(0,576)]),.base (.forbidden [(1,130),(2,272),(3,576)]),.base (.forbidden [(1,130),(3,272),(0,576)]),.base (.forbidden [(1,130),(3,272),(2,576)]),.base (.forbidden [(2,130),(3,272),(0,576)]),.base (.forbidden [(0,130),(1,288),(2,528)]),.base (.forbidden [(0,130),(1,288),(3,528)]),.base (.forbidden [(0,130),(2,288),(1,528)])]
private theorem ok6952 : sourceBatch canon pool i pins db 6952 t6952=true := by decide +kernel
theorem src6960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6960 := sourceExtend h (src6952 h) ok6952
private def t6960 : Array Src := #[.base (.forbidden [(0,130),(2,288),(3,528)]),.base (.forbidden [(0,130),(3,288),(1,528)]),.base (.forbidden [(0,130),(3,288),(2,528)]),.base (.forbidden [(1,130),(0,288),(2,528)]),.base (.forbidden [(1,130),(0,288),(3,528)]),.base (.forbidden [(1,130),(2,288),(0,528)]),.base (.forbidden [(1,130),(2,288),(3,528)]),.base (.forbidden [(1,130),(3,288),(0,528)])]
private theorem ok6960 : sourceBatch canon pool i pins db 6960 t6960=true := by decide +kernel
theorem src6968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6968 := sourceExtend h (src6960 h) ok6960
private def t6968 : Array Src := #[.base (.forbidden [(1,130),(3,288),(2,528)]),.base (.forbidden [(0,130),(1,288),(2,576)]),.base (.forbidden [(0,130),(1,288),(3,576)]),.base (.forbidden [(0,130),(2,288),(1,576)]),.base (.forbidden [(0,130),(2,288),(3,576)]),.base (.forbidden [(0,130),(3,288),(1,576)]),.base (.forbidden [(0,130),(3,288),(2,576)]),.base (.forbidden [(1,130),(0,288),(2,576)])]
private theorem ok6968 : sourceBatch canon pool i pins db 6968 t6968=true := by decide +kernel
theorem src6976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6976 := sourceExtend h (src6968 h) ok6968
end FiveSorted
