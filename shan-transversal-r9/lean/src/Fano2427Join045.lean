import Fano2427Join041
import Fano2427Join044
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r45 : List Record := r41++r44
theorem src45 : r45.map raw = (choose 5 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18, 34]++·) := joinRaw src41 src44
theorem chk45 : r45.all okA=true := joinOK chk41 chk44
end ShanDenseSearch.Fano2427Design
