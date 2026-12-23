import Fano2427Join036
import Fano2427Join059
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r60 : List Record := r36++r59
theorem src60 : r60.map raw = (choose 7 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65]++·) := joinRaw src36 src59
theorem chk60 : r60.all okA=true := joinOK chk36 chk59
end ShanDenseSearch.Fano2427Design
