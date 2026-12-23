import FourPaschPin00Physical
import FourPaschPin01Physical
import FourPaschPin02Physical
import FourPaschPin03Physical
import FourPaschPin04Physical
import FourPaschPin05Physical
import FourPaschPin06Physical
import FourPaschPin07Physical
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
def eight : List (List Pick) := [FourPaschPin00Pins,FourPaschPin01Pins,FourPaschPin02Pins,FourPaschPin03Pins,FourPaschPin04Pins,FourPaschPin05Pins,FourPaschPin06Pins,FourPaschPin07Pins]
theorem eight_pinned_excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) {z : List Pick} (hz : z∈eight) (hpin : ∀ p∈z,chosen rs p) : False := by
  simp only [eight,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact FourPaschPin00Excluded h hpin
  · exact FourPaschPin01Excluded h hpin
  · exact FourPaschPin02Excluded h hpin
  · exact FourPaschPin03Excluded h hpin
  · exact FourPaschPin04Excluded h hpin
  · exact FourPaschPin05Excluded h hpin
  · exact FourPaschPin06Excluded h hpin
  · exact FourPaschPin07Excluded h hpin
#print axioms eight_pinned_excluded
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
