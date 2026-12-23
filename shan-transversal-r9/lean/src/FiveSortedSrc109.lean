import FiveSortedSrc108

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t6976 : Array Src := #[.base (.forbidden [(1,130),(0,288),(3,576)]),.base (.forbidden [(1,130),(2,288),(0,576)]),.base (.forbidden [(1,130),(2,288),(3,576)]),.base (.forbidden [(1,130),(3,288),(0,576)]),.base (.forbidden [(1,130),(3,288),(2,576)]),.base (.forbidden [(2,130),(1,288),(0,576)]),.base (.forbidden [(0,130),(1,320),(2,516)]),.base (.forbidden [(0,130),(1,320),(3,516)])]
private theorem ok6976 : sourceBatch canon pool i pins db 6976 t6976=true := by decide +kernel
theorem src6984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6984 := sourceExtend h (src6976 h) ok6976
private def t6984 : Array Src := #[.base (.forbidden [(0,130),(2,320),(1,516)]),.base (.forbidden [(0,130),(2,320),(3,516)]),.base (.forbidden [(0,130),(3,320),(1,516)]),.base (.forbidden [(0,130),(3,320),(2,516)]),.base (.forbidden [(1,130),(0,320),(2,516)]),.base (.forbidden [(1,130),(0,320),(3,516)]),.base (.forbidden [(1,130),(2,320),(0,516)]),.base (.forbidden [(1,130),(2,320),(3,516)])]
private theorem ok6984 : sourceBatch canon pool i pins db 6984 t6984=true := by decide +kernel
theorem src6992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 6992 := sourceExtend h (src6984 h) ok6984
private def t6992 : Array Src := #[.base (.forbidden [(1,130),(3,320),(0,516)]),.base (.forbidden [(1,130),(3,320),(2,516)]),.base (.forbidden [(2,130),(0,320),(1,516)]),.base (.forbidden [(0,130),(1,320),(2,520)]),.base (.forbidden [(0,130),(1,320),(3,520)]),.base (.forbidden [(0,130),(2,320),(1,520)]),.base (.forbidden [(0,130),(2,320),(3,520)]),.base (.forbidden [(0,130),(3,320),(1,520)])]
private theorem ok6992 : sourceBatch canon pool i pins db 6992 t6992=true := by decide +kernel
theorem src7000 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7000 := sourceExtend h (src6992 h) ok6992
private def t7000 : Array Src := #[.base (.forbidden [(0,130),(3,320),(2,520)]),.base (.forbidden [(1,130),(0,320),(2,520)]),.base (.forbidden [(1,130),(0,320),(3,520)]),.base (.forbidden [(1,130),(2,320),(0,520)]),.base (.forbidden [(1,130),(2,320),(3,520)]),.base (.forbidden [(1,130),(3,320),(0,520)]),.base (.forbidden [(1,130),(3,320),(2,520)]),.base (.forbidden [(2,130),(1,320),(0,520)])]
private theorem ok7000 : sourceBatch canon pool i pins db 7000 t7000=true := by decide +kernel
theorem src7008 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7008 := sourceExtend h (src7000 h) ok7000
private def t7008 : Array Src := #[.base (.forbidden [(3,130),(2,320),(0,520)]),.base (.forbidden [(0,130),(1,320),(2,528)]),.base (.forbidden [(0,130),(1,320),(3,528)]),.base (.forbidden [(0,130),(2,320),(1,528)]),.base (.forbidden [(0,130),(2,320),(3,528)]),.base (.forbidden [(0,130),(3,320),(1,528)]),.base (.forbidden [(0,130),(3,320),(2,528)]),.base (.forbidden [(1,130),(0,320),(2,528)])]
private theorem ok7008 : sourceBatch canon pool i pins db 7008 t7008=true := by decide +kernel
theorem src7016 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7016 := sourceExtend h (src7008 h) ok7008
private def t7016 : Array Src := #[.base (.forbidden [(1,130),(0,320),(3,528)]),.base (.forbidden [(1,130),(2,320),(0,528)]),.base (.forbidden [(1,130),(2,320),(3,528)]),.base (.forbidden [(1,130),(3,320),(0,528)]),.base (.forbidden [(1,130),(3,320),(2,528)]),.base (.forbidden [(0,130),(1,320),(2,544)]),.base (.forbidden [(0,130),(1,320),(3,544)]),.base (.forbidden [(0,130),(2,320),(1,544)])]
private theorem ok7016 : sourceBatch canon pool i pins db 7016 t7016=true := by decide +kernel
theorem src7024 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7024 := sourceExtend h (src7016 h) ok7016
private def t7024 : Array Src := #[.base (.forbidden [(0,130),(2,320),(3,544)]),.base (.forbidden [(0,130),(3,320),(1,544)]),.base (.forbidden [(0,130),(3,320),(2,544)]),.base (.forbidden [(1,130),(0,320),(2,544)]),.base (.forbidden [(1,130),(0,320),(3,544)]),.base (.forbidden [(1,130),(2,320),(0,544)]),.base (.forbidden [(1,130),(2,320),(3,544)]),.base (.forbidden [(1,130),(3,320),(0,544)])]
private theorem ok7024 : sourceBatch canon pool i pins db 7024 t7024=true := by decide +kernel
theorem src7032 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7032 := sourceExtend h (src7024 h) ok7024
private def t7032 : Array Src := #[.base (.forbidden [(1,130),(3,320),(2,544)]),.base (.forbidden [(2,130),(0,320),(1,544)]),.base (.forbidden [(2,130),(1,320),(3,544)]),.base (.forbidden [(0,132),(1,257),(2,528)]),.base (.forbidden [(0,132),(1,257),(3,528)]),.base (.forbidden [(0,132),(2,257),(1,528)]),.base (.forbidden [(0,132),(2,257),(3,528)]),.base (.forbidden [(0,132),(3,257),(1,528)])]
private theorem ok7032 : sourceBatch canon pool i pins db 7032 t7032=true := by decide +kernel
theorem src7040 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 7040 := sourceExtend h (src7032 h) ok7032
end FiveSorted
