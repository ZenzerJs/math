import Fano2427Join072
import Fano2427Route073
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r74 : List Record := r72++r73
theorem src74 : r74.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 18]++·) := joinRaw src72 src73
theorem chk74 : r74.all okA=true := joinOK chk72 chk73
end ShanDenseSearch.Fano2427Design
