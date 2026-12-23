import Fano2427Join120
import Fano2427Route121
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r122 : List Record := r120++r121
theorem src122 : r122.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 18, 34]++·) := joinRaw src120 src121
theorem chk122 : r122.all okA=true := joinOK chk120 chk121
end ShanDenseSearch.Fano2427Design
