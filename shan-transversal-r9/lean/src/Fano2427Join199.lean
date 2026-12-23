import Fano2427Join185
import Fano2427Join198
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r199 : List Record := r185++r198
theorem src199 : r199.map raw = (choose 10 [33, 65, 10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9]++·) := joinRaw src185 src198
theorem chk199 : r199.all okA=true := joinOK chk185 chk198
end ShanDenseSearch.Fano2427Design
