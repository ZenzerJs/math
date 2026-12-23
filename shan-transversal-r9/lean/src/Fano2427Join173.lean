import Fano2427Join163
import Fano2427Join172
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r173 : List Record := r163++r172
theorem src173 : r173.map raw = (choose 8 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65]++·) := joinRaw src163 src172
theorem chk173 : r173.all okA=true := joinOK chk163 chk172
end ShanDenseSearch.Fano2427Design
