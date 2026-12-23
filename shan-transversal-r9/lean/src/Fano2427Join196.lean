import Fano2427Join194
import Fano2427Route195
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r196 : List Record := r194++r195
theorem src196 : r196.map raw = (choose 9 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 65]++·) := joinRaw src194 src195
theorem chk196 : r196.all okA=true := joinOK chk194 chk195
end ShanDenseSearch.Fano2427Design
