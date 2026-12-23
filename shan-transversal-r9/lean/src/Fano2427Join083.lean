import Fano2427Join075
import Fano2427Join082
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r83 : List Record := r75++r82
theorem src83 : r83.map raw = (choose 7 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10]++·) := joinRaw src75 src82
theorem chk83 : r83.all okA=true := joinOK chk75 chk82
end ShanDenseSearch.Fano2427Design
