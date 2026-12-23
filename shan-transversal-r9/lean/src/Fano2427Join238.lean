import Fano2427Join236
import Fano2427Route237
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r238 : List Record := r236++r237
theorem src238 : r238.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 10, 18, 34]++·) := joinRaw src236 src237
theorem chk238 : r238.all okA=true := joinOK chk236 chk237
end ShanDenseSearch.Fano2427Design
