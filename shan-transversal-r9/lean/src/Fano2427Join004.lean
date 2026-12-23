import Fano2427Route000
import Fano2427Join003
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r4 : List Record := r0++r3
theorem src4 : r4.map raw = (choose 3 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 18, 34, 66]++·) := joinRaw src0 src3
theorem chk4 : r4.all okA=true := joinOK chk0 chk3
end ShanDenseSearch.Fano2427Design
