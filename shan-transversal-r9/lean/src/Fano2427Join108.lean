import Fano2427Join106
import Fano2427Route107
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r108 : List Record := r106++r107
theorem src108 : r108.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18]++·) := joinRaw src106 src107
theorem chk108 : r108.all okA=true := joinOK chk106 chk107
end ShanDenseSearch.Fano2427Design
