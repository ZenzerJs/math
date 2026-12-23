import Fano2427Route066
import Fano2427Route067
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r68 : List Record := r66++r67
theorem src68 : r68.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10, 18, 34]++·) := joinRaw src66 src67
theorem chk68 : r68.all okA=true := joinOK chk66 chk67
end ShanDenseSearch.Fano2427Design
