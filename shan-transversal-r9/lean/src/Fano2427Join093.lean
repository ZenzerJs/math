import Fano2427Join083
import Fano2427Join092
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r93 : List Record := r83++r92
theorem src93 : r93.map raw = (choose 8 [10, 18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33]++·) := joinRaw src83 src92
theorem chk93 : r93.all okA=true := joinOK chk83 chk92
end ShanDenseSearch.Fano2427Design
