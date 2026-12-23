import Fano2427Join122
import Fano2427Route123
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r124 : List Record := r122++r123
theorem src124 : r124.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 18]++·) := joinRaw src122 src123
theorem chk124 : r124.all okA=true := joinOK chk122 chk123
end ShanDenseSearch.Fano2427Design
