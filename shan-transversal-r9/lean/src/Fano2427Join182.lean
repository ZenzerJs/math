import Fano2427Join180
import Fano2427Route181
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r182 : List Record := r180++r181
theorem src182 : r182.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 10]++·) := joinRaw src180 src181
theorem chk182 : r182.all okA=true := joinOK chk180 chk181
end ShanDenseSearch.Fano2427Design
