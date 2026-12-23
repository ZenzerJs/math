import Fano2427Join134
import Fano2427Route135
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r136 : List Record := r134++r135
theorem src136 : r136.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 10]++·) := joinRaw src134 src135
theorem chk136 : r136.all okA=true := joinOK chk134 chk135
end ShanDenseSearch.Fano2427Design
