import Fano2427Join004
import Fano2427Join009
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r10 : List Record := r4++r9
theorem src10 : r10.map raw = (choose 4 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 34]++·) := joinRaw src4 src9
theorem chk10 : r10.all okA=true := joinOK chk4 chk9
end ShanDenseSearch.Fano2427Design
