import Fano2427Join132
import Fano2427Route133
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r134 : List Record := r132++r133
theorem src134 : r134.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 10, 18]++·) := joinRaw src132 src133
theorem chk134 : r134.all okA=true := joinOK chk132 chk133
end ShanDenseSearch.Fano2427Design
