import Fano2427Join039
import Fano2427Route040
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r41 : List Record := r39++r40
theorem src41 : r41.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18, 34, 66]++·) := joinRaw src39 src40
theorem chk41 : r41.all okA=true := joinOK chk39 chk40
end ShanDenseSearch.Fano2427Design
