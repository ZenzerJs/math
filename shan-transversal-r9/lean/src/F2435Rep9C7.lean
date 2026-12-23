import F2435Rep9C6
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p32 : FanoMRV.Plan := #[(4, #[0,2,0,3,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,5,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
def p33 : FanoMRV.Plan := #[(4, #[0,0,2,3,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,5,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
def p34 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(3, #[0,3,6,0,0,0,0]),(7, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[7,0,0,0,0,0,0]),(7, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[10,0,0,0,0,0,0]),(3, #[0,11,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p36 : FanoMRV.Plan := #[(6, #[2,0,0,0,14,0,0]),(3, #[0,3,4,5,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(15, #[6,0,8,0,0,0,0]),(9, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,9,0,0,11,0,0]),(8, #[0,0,0,10,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[12,0,0,13,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,15,16,17,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(15, #[18,0,21,0,0,0,0]),(16, #[0,19,0,0,0,0,0]),(9, #[20,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(7, #[0,0,22,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [8449,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(8, #[2,0,0,4,0,0,0]),(12, #[0,0,0,3,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [8480,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,4640,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
end ShanDenseSearch.Fano2435.Rep9
