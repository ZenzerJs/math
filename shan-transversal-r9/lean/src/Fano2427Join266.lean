import Fano2427Join264
import Fano2427Route265
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r266 : List Record := r264++r265
theorem src266 : r266.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([33, 65, 10, 18]++·) := joinRaw src264 src265
theorem chk266 : r266.all okA=true := joinOK chk264 chk265
end ShanDenseSearch.Fano2427Design
