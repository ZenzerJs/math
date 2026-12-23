import Fano2427Route061
import Fano2427Route062
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r63 : List Record := r61++r62
theorem src63 : r63.map raw = (choose 3 [20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 18, 34, 66, 12]++·) := joinRaw src61 src62
theorem chk63 : r63.all okA=true := joinOK chk61 chk62
end ShanDenseSearch.Fano2427Design
