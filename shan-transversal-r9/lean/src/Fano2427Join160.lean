import Fano2427Join158
import Fano2427Route159
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r160 : List Record := r158++r159
theorem src160 : r160.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10, 34]++·) := joinRaw src158 src159
theorem chk160 : r160.all okA=true := joinOK chk158 chk159
end ShanDenseSearch.Fano2427Design
