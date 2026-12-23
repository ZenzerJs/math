import Fano2427Join060
import Fano2427Join093
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r94 : List Record := r60++r93
theorem src94 : r94.map raw = (choose 8 [65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33]++·) := joinRaw src60 src93
theorem chk94 : r94.all okA=true := joinOK chk60 chk93
end ShanDenseSearch.Fano2427Design
