import Fano2427Join268
import Fano2427Route269
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r270 : List Record := r268++r269
theorem src270 : r270.map raw = (choose 9 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([33, 65]++·) := joinRaw src268 src269
theorem chk270 : r270.all okA=true := joinOK chk268 chk269
end ShanDenseSearch.Fano2427Design
