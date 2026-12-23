import FiveSortedSrc76

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t4928 : Array Src := #[.base (.forbidden [(1,67),(0,136),(2,516)]),.base (.forbidden [(1,67),(0,136),(3,516)]),.base (.forbidden [(1,67),(2,136),(0,516)]),.base (.forbidden [(1,67),(2,136),(3,516)]),.base (.forbidden [(1,67),(3,136),(2,516)]),.base (.forbidden [(2,67),(0,136),(1,516)]),.base (.forbidden [(2,67),(1,136),(0,516)]),.base (.forbidden [(2,67),(1,136),(3,516)])]
private theorem ok4928 : sourceBatch canon pool i pins db 4928 t4928=true := by decide +kernel
theorem src4936 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4936 := sourceExtend h (src4928 h) ok4928
private def t4936 : Array Src := #[.base (.forbidden [(2,67),(3,136),(1,516)]),.base (.forbidden [(3,67),(0,136),(1,516)]),.base (.forbidden [(3,67),(0,136),(2,516)]),.base (.forbidden [(3,67),(1,136),(0,516)]),.base (.forbidden [(3,67),(1,136),(2,516)]),.base (.forbidden [(3,67),(2,136),(0,516)]),.base (.forbidden [(3,67),(2,136),(1,516)]),.base (.forbidden [(0,67),(1,136),(2,528)])]
private theorem ok4936 : sourceBatch canon pool i pins db 4936 t4936=true := by decide +kernel
theorem src4944 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4944 := sourceExtend h (src4936 h) ok4936
private def t4944 : Array Src := #[.base (.forbidden [(0,67),(1,136),(3,528)]),.base (.forbidden [(0,67),(3,136),(2,528)]),.base (.forbidden [(1,67),(0,136),(2,528)]),.base (.forbidden [(1,67),(0,136),(3,528)]),.base (.forbidden [(1,67),(2,136),(0,528)]),.base (.forbidden [(1,67),(2,136),(3,528)]),.base (.forbidden [(2,67),(0,136),(1,528)]),.base (.forbidden [(2,67),(1,136),(0,528)])]
private theorem ok4944 : sourceBatch canon pool i pins db 4944 t4944=true := by decide +kernel
theorem src4952 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4952 := sourceExtend h (src4944 h) ok4944
private def t4952 : Array Src := #[.base (.forbidden [(2,67),(1,136),(3,528)]),.base (.forbidden [(3,67),(0,136),(2,528)]),.base (.forbidden [(3,67),(1,136),(0,528)]),.base (.forbidden [(3,67),(1,136),(2,528)]),.base (.forbidden [(3,67),(2,136),(0,528)]),.base (.forbidden [(3,67),(2,136),(1,528)]),.base (.forbidden [(0,67),(1,136),(2,544)]),.base (.forbidden [(0,67),(1,136),(3,544)])]
private theorem ok4952 : sourceBatch canon pool i pins db 4952 t4952=true := by decide +kernel
theorem src4960 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4960 := sourceExtend h (src4952 h) ok4952
private def t4960 : Array Src := #[.base (.forbidden [(1,67),(0,136),(2,544)]),.base (.forbidden [(1,67),(0,136),(3,544)]),.base (.forbidden [(1,67),(2,136),(0,544)]),.base (.forbidden [(1,67),(2,136),(3,544)]),.base (.forbidden [(2,67),(0,136),(1,544)]),.base (.forbidden [(2,67),(1,136),(0,544)]),.base (.forbidden [(2,67),(1,136),(3,544)]),.base (.forbidden [(2,67),(3,136),(1,544)])]
private theorem ok4960 : sourceBatch canon pool i pins db 4960 t4960=true := by decide +kernel
theorem src4968 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4968 := sourceExtend h (src4960 h) ok4960
private def t4968 : Array Src := #[.base (.forbidden [(3,67),(0,136),(1,544)]),.base (.forbidden [(3,67),(0,136),(2,544)]),.base (.forbidden [(3,67),(1,136),(0,544)]),.base (.forbidden [(3,67),(1,136),(2,544)]),.base (.forbidden [(3,67),(2,136),(0,544)]),.base (.forbidden [(3,67),(2,136),(1,544)]),.base (.forbidden [(0,67),(1,136),(2,768)]),.base (.forbidden [(0,67),(1,136),(3,768)])]
private theorem ok4968 : sourceBatch canon pool i pins db 4968 t4968=true := by decide +kernel
theorem src4976 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4976 := sourceExtend h (src4968 h) ok4968
private def t4976 : Array Src := #[.base (.forbidden [(0,67),(2,136),(1,768)]),.base (.forbidden [(0,67),(2,136),(3,768)]),.base (.forbidden [(1,67),(0,136),(2,768)]),.base (.forbidden [(1,67),(2,136),(0,768)]),.base (.forbidden [(1,67),(2,136),(3,768)]),.base (.forbidden [(2,67),(0,136),(1,768)]),.base (.forbidden [(2,67),(1,136),(0,768)]),.base (.forbidden [(2,67),(1,136),(3,768)])]
private theorem ok4976 : sourceBatch canon pool i pins db 4976 t4976=true := by decide +kernel
theorem src4984 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4984 := sourceExtend h (src4976 h) ok4976
private def t4984 : Array Src := #[.base (.forbidden [(2,67),(3,136),(0,768)]),.base (.forbidden [(2,67),(3,136),(1,768)]),.base (.forbidden [(3,67),(0,136),(1,768)]),.base (.forbidden [(3,67),(0,136),(2,768)]),.base (.forbidden [(3,67),(1,136),(0,768)]),.base (.forbidden [(3,67),(1,136),(2,768)]),.base (.forbidden [(3,67),(2,136),(0,768)]),.base (.forbidden [(3,67),(2,136),(1,768)])]
private theorem ok4984 : sourceBatch canon pool i pins db 4984 t4984=true := by decide +kernel
theorem src4992 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 4992 := sourceExtend h (src4984 h) ok4984
end FiveSorted
