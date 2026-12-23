import Fano2427Join056
import Fano2427Route057
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r58 : List Record := r56++r57
theorem src58 : r58.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65]++·) := joinRaw src56 src57
theorem chk58 : r58.all okA=true := joinOK chk56 chk57
end ShanDenseSearch.Fano2427Design
