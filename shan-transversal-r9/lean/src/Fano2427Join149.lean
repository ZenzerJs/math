import Fano2427Join145
import Fano2427Join148
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r149 : List Record := r145++r148
theorem src149 : r149.map raw = (choose 5 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 18, 34]++·) := joinRaw src145 src148
theorem chk149 : r149.all okA=true := joinOK chk145 chk148
end ShanDenseSearch.Fano2427Design
