import Fano2427Join196
import Fano2427Route197
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r198 : List Record := r196++r197
theorem src198 : r198.map raw = (choose 10 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9]++·) := joinRaw src196 src197
theorem chk198 : r198.all okA=true := joinOK chk196 chk197
end ShanDenseSearch.Fano2427Design
