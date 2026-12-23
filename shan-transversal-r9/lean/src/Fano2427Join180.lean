import Fano2427Join178
import Fano2427Route179
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r180 : List Record := r178++r179
theorem src180 : r180.map raw = (choose 7 [34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 10, 18]++·) := joinRaw src178 src179
theorem chk180 : r180.all okA=true := joinOK chk178 chk179
end ShanDenseSearch.Fano2427Design
