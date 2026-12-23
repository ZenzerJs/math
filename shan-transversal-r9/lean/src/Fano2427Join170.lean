import Fano2427Join168
import Fano2427Route169
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r170 : List Record := r168++r169
theorem src170 : r170.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 18]++·) := joinRaw src168 src169
theorem chk170 : r170.all okA=true := joinOK chk168 chk169
end ShanDenseSearch.Fano2427Design
