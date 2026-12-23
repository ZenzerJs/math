import Fano2427Join109
import Fano2427Join116
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r117 : List Record := r109++r116
theorem src117 : r117.map raw = (choose 7 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10]++·) := joinRaw src109 src116
theorem chk117 : r117.all okA=true := joinOK chk109 chk116
end ShanDenseSearch.Fano2427Design
