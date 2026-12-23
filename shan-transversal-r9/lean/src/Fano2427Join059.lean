import Fano2427Join051
import Fano2427Join058
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r59 : List Record := r51++r58
theorem src59 : r59.map raw = (choose 7 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65]++·) := joinRaw src51 src58
theorem chk59 : r59.all okA=true := joinOK chk51 chk58
end ShanDenseSearch.Fano2427Design
