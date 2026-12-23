import Fano2427Join086
import Fano2427Route087
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r88 : List Record := r86++r87
theorem src88 : r88.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 18, 34]++·) := joinRaw src86 src87
theorem chk88 : r88.all okA=true := joinOK chk86 chk87
end ShanDenseSearch.Fano2427Design
