import Fano2427Route186
import Fano2427Route187
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r188 : List Record := r186++r187
theorem src188 : r188.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([9, 65, 10, 18, 34, 66]++·) := joinRaw src186 src187
theorem chk188 : r188.all okA=true := joinOK chk186 chk187
end ShanDenseSearch.Fano2427Design
