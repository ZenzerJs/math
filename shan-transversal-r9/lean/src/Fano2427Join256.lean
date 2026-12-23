import Fano2427Join254
import Fano2427Route255
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r256 : List Record := r254++r255
theorem src256 : r256.map raw = (choose 9 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 65]++·) := joinRaw src254 src255
theorem chk256 : r256.all okA=true := joinOK chk254 chk255
end ShanDenseSearch.Fano2427Design
