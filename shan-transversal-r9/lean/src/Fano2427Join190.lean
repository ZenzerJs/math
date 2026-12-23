import Fano2427Join188
import Fano2427Route189
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r190 : List Record := r188++r189
theorem src190 : r190.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 65, 10, 18, 34]++·) := joinRaw src188 src189
theorem chk190 : r190.all okA=true := joinOK chk188 chk189
end ShanDenseSearch.Fano2427Design
