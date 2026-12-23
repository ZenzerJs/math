import Fano2427Join023
import Fano2427Route024
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r25 : List Record := r23++r24
theorem src25 : r25.map raw = (choose 4 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 34, 66]++·) := joinRaw src23 src24
theorem chk25 : r25.all okA=true := joinOK chk23 chk24
end ShanDenseSearch.Fano2427Design
