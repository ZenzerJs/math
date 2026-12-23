import Fano2427Join080
import Fano2427Route081
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r82 : List Record := r80++r81
theorem src82 : r82.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 10]++·) := joinRaw src80 src81
theorem chk82 : r82.all okA=true := joinOK chk80 chk81
end ShanDenseSearch.Fano2427Design
