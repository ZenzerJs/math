import B51FourMaskRUPSource
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def slab (canon pool : List Nat) (a len : Nat) : Bool :=
  (List.range len).all (fun j=> !(allow canon (a+j)) || pool.contains (a+j))
theorem slabJoin {canon pool : List Nat} {a n m : Nat}
    (h : slab canon pool a n=true) (k : slab canon pool (a+n) m=true) : slab canon pool a (n+m)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  by_cases hb : i<n
  · exact List.all_eq_true.mp h i (List.mem_range.mpr hb)
  · have hh := List.all_eq_true.mp k (i-n) (List.mem_range.mpr (by omega))
    have eq : a+n+(i-n)=a+i := by omega
    simpa only [eq] using hh
theorem pool_done {canon pool : List Nat} (h : slab canon pool 0 1024=true) : poolOK canon pool=true := by
  simpa only [slab,poolOK,Nat.zero_add] using h
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
