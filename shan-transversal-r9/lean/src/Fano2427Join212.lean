import Fano2427Route210
import Fano2427Route211
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r212 : List Record := r210++r211
theorem src212 : r212.map raw = (choose 5 [12, 20, 36, 68, 72, 80, 96]).map ([17, 33, 65, 10, 18, 66]++·) := joinRaw src210 src211
theorem chk212 : r212.all okA=true := joinOK chk210 chk211
end ShanDenseSearch.Fano2427Design
