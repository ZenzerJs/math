import Fano2427Join103
import Fano2427Join108
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r109 : List Record := r103++r108
theorem src109 : r109.map raw = (choose 6 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 65, 10, 18]++·) := joinRaw src103 src108
theorem chk109 : r109.all okA=true := joinOK chk103 chk108
end ShanDenseSearch.Fano2427Design
