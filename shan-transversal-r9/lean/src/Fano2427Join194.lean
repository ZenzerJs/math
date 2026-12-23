import Fano2427Join192
import Fano2427Route193
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r194 : List Record := r192++r193
theorem src194 : r194.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 65, 10]++·) := joinRaw src192 src193
theorem chk194 : r194.all okA=true := joinOK chk192 chk193
end ShanDenseSearch.Fano2427Design
