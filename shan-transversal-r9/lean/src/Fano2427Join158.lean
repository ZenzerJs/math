import Fano2427Route156
import Fano2427Route157
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r158 : List Record := r156++r157
theorem src158 : r158.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 34, 66]++·) := joinRaw src156 src157
theorem chk158 : r158.all okA=true := joinOK chk156 chk157
end ShanDenseSearch.Fano2427Design
