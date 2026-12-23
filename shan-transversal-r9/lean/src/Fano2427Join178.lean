import Fano2427Join176
import Fano2427Route177
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r178 : List Record := r176++r177
theorem src178 : r178.map raw = (choose 6 [66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 10, 18, 34]++·) := joinRaw src176 src177
theorem chk178 : r178.all okA=true := joinOK chk176 chk177
end ShanDenseSearch.Fano2427Design
