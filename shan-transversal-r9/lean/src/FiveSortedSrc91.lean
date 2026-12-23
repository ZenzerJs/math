import FiveSortedSrc90

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FiveSorted
open ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause OML.MaskRUP
private def t5824 : Array Src := #[.base (.forbidden [(1,72),(0,129),(3,544)]),.base (.forbidden [(2,72),(0,129),(1,544)]),.base (.forbidden [(2,72),(0,129),(3,544)]),.base (.forbidden [(3,72),(0,129),(1,544)]),.base (.forbidden [(3,72),(0,129),(2,544)]),.base (.forbidden [(0,72),(1,129),(3,768)]),.base (.forbidden [(0,72),(2,129),(3,768)]),.base (.forbidden [(1,72),(0,129),(2,768)])]
private theorem ok5824 : sourceBatch canon pool i pins db 5824 t5824=true := by decide +kernel
theorem src5832 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5832 := sourceExtend h (src5824 h) ok5824
private def t5832 : Array Src := #[.base (.forbidden [(1,72),(0,129),(3,768)]),.base (.forbidden [(2,72),(0,129),(1,768)]),.base (.forbidden [(2,72),(0,129),(3,768)]),.base (.forbidden [(3,72),(0,129),(1,768)]),.base (.forbidden [(3,72),(0,129),(2,768)]),.base (.forbidden [(0,72),(1,130),(2,260)]),.base (.forbidden [(0,72),(1,130),(3,260)]),.base (.forbidden [(1,72),(0,130),(2,260)])]
private theorem ok5832 : sourceBatch canon pool i pins db 5832 t5832=true := by decide +kernel
theorem src5840 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5840 := sourceExtend h (src5832 h) ok5832
private def t5840 : Array Src := #[.base (.forbidden [(1,72),(0,130),(3,260)]),.base (.forbidden [(2,72),(0,130),(1,260)]),.base (.forbidden [(2,72),(0,130),(3,260)]),.base (.forbidden [(2,72),(1,130),(0,260)]),.base (.forbidden [(2,72),(1,130),(3,260)]),.base (.forbidden [(3,72),(0,130),(1,260)]),.base (.forbidden [(3,72),(0,130),(2,260)]),.base (.forbidden [(3,72),(1,130),(0,260)])]
private theorem ok5840 : sourceBatch canon pool i pins db 5840 t5840=true := by decide +kernel
theorem src5848 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5848 := sourceExtend h (src5840 h) ok5840
private def t5848 : Array Src := #[.base (.forbidden [(3,72),(1,130),(2,260)]),.base (.forbidden [(0,72),(1,130),(2,516)]),.base (.forbidden [(0,72),(1,130),(3,516)]),.base (.forbidden [(1,72),(0,130),(2,516)]),.base (.forbidden [(1,72),(0,130),(3,516)]),.base (.forbidden [(2,72),(0,130),(1,516)]),.base (.forbidden [(2,72),(0,130),(3,516)]),.base (.forbidden [(2,72),(1,130),(0,516)])]
private theorem ok5848 : sourceBatch canon pool i pins db 5848 t5848=true := by decide +kernel
theorem src5856 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5856 := sourceExtend h (src5848 h) ok5848
private def t5856 : Array Src := #[.base (.forbidden [(2,72),(1,130),(3,516)]),.base (.forbidden [(3,72),(0,130),(1,516)]),.base (.forbidden [(3,72),(0,130),(2,516)]),.base (.forbidden [(3,72),(1,130),(0,516)]),.base (.forbidden [(3,72),(1,130),(2,516)]),.base (.forbidden [(0,72),(1,130),(2,768)]),.base (.forbidden [(0,72),(1,130),(3,768)]),.base (.forbidden [(0,72),(2,130),(3,768)])]
private theorem ok5856 : sourceBatch canon pool i pins db 5856 t5856=true := by decide +kernel
theorem src5864 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5864 := sourceExtend h (src5856 h) ok5856
private def t5864 : Array Src := #[.base (.forbidden [(1,72),(0,130),(2,768)]),.base (.forbidden [(1,72),(0,130),(3,768)]),.base (.forbidden [(2,72),(0,130),(1,768)]),.base (.forbidden [(2,72),(0,130),(3,768)]),.base (.forbidden [(2,72),(1,130),(0,768)]),.base (.forbidden [(2,72),(1,130),(3,768)]),.base (.forbidden [(3,72),(0,130),(1,768)]),.base (.forbidden [(3,72),(0,130),(2,768)])]
private theorem ok5864 : sourceBatch canon pool i pins db 5864 t5864=true := by decide +kernel
theorem src5872 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5872 := sourceExtend h (src5864 h) ok5864
private def t5872 : Array Src := #[.base (.forbidden [(3,72),(1,130),(0,768)]),.base (.forbidden [(3,72),(1,130),(2,768)]),.base (.forbidden [(0,72),(1,132),(2,258)]),.base (.forbidden [(0,72),(1,132),(3,258)]),.base (.forbidden [(0,72),(2,132),(3,258)]),.base (.forbidden [(1,72),(0,132),(2,258)]),.base (.forbidden [(1,72),(0,132),(3,258)]),.base (.forbidden [(1,72),(2,132),(0,258)])]
private theorem ok5872 : sourceBatch canon pool i pins db 5872 t5872=true := by decide +kernel
theorem src5880 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5880 := sourceExtend h (src5872 h) ok5872
private def t5880 : Array Src := #[.base (.forbidden [(1,72),(2,132),(3,258)]),.base (.forbidden [(1,72),(3,132),(0,258)]),.base (.forbidden [(2,72),(0,132),(1,258)]),.base (.forbidden [(2,72),(0,132),(3,258)]),.base (.forbidden [(2,72),(1,132),(0,258)]),.base (.forbidden [(2,72),(1,132),(3,258)]),.base (.forbidden [(3,72),(0,132),(1,258)]),.base (.forbidden [(3,72),(0,132),(2,258)])]
private theorem ok5880 : sourceBatch canon pool i pins db 5880 t5880=true := by decide +kernel
theorem src5888 {rs} (h : Ctx canon pool i pins rs) : Prefix (valOf pool rs) db 5888 := sourceExtend h (src5880 h) ok5880
end FiveSorted
