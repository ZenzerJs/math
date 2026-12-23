import Fano2427Route026
import Fano2427Route027
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r28 : List Record := r26++r27
theorem src28 : r28.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 10, 34]++·) := joinRaw src26 src27
theorem chk28 : r28.all okA=true := joinOK chk26 chk27
end ShanDenseSearch.Fano2427Design
