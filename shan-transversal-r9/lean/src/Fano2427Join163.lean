import Fano2427Join155
import Fano2427Join162
namespace ShanDenseSearch.Fano2427Design
open ShanDenseSemantics Fano13 Fano12
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 34000
def r163 : List Record := r155++r162
theorem src163 : r163.map raw = (choose 7 [18, 34, 66, 12, 20, 36, 68, 72, 80, 96]).map ([9, 33, 65, 10]++·) := joinRaw src155 src162
theorem chk163 : r163.all okA=true := joinOK chk155 chk162
end ShanDenseSearch.Fano2427Design
