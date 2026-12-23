import Fano2427Join114
import Fano2427Route115
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r116 : List Record := r114++r115
theorem src116 : r116.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10]++·) := joinRaw src114 src115
theorem chk116 : r116.all okA=true := joinOK chk114 chk115
end ShanDenseSearch.Fano2427Design
