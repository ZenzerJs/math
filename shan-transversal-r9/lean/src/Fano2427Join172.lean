import Fano2427Join170
import Fano2427Route171
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r172 : List Record := r170++r171
theorem src172 : r172.map raw = (choose 8 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65]++·) := joinRaw src170 src171
theorem chk172 : r172.all okA=true := joinOK chk170 chk171
end ShanDenseSearch.Fano2427Design
