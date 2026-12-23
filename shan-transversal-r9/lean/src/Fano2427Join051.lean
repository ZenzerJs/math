import Fano2427Join045
import Fano2427Join050
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r51 : List Record := r45++r50
theorem src51 : r51.map raw = (choose 6 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 17, 33, 65, 18]++·) := joinRaw src45 src50
theorem chk51 : r51.all okA=true := joinOK chk45 chk50
end ShanDenseSearch.Fano2427Design
