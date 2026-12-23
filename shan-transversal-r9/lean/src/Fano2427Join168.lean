import Fano2427Join166
import Fano2427Route167
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r168 : List Record := r166++r167
theorem src168 : r168.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 18, 34]++·) := joinRaw src166 src167
theorem chk168 : r168.all okA=true := joinOK chk166 chk167
end ShanDenseSearch.Fano2427Design
