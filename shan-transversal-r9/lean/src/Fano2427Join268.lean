import Fano2427Join266
import Fano2427Route267
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r268 : List Record := r266++r267
theorem src268 : r268.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([33, 65, 10]++·) := joinRaw src266 src267
theorem chk268 : r268.all okA=true := joinOK chk266 chk267
end ShanDenseSearch.Fano2427Design
