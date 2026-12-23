import Fano2427Join252
import Fano2427Route253
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r254 : List Record := r252++r253
theorem src254 : r254.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([17, 65, 10]++·) := joinRaw src252 src253
theorem chk254 : r254.all okA=true := joinOK chk252 chk253
end ShanDenseSearch.Fano2427Design
