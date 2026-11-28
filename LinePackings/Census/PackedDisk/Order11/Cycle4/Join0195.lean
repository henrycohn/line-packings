module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0780
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0781
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0782
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0783
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0193
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0194

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a31200 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0780.g31200 ⟨a31199, a31198, a31192, a31190, trivial, a31189, trivial⟩

theorem a31201 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0780.g31201 ⟨a31200, a31183, a31154, a31147, trivial, a31140, trivial⟩

theorem a31202 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0780.g31202 ⟨a31201, a31120, a31000, a30970, trivial, trivial⟩

theorem a31203 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0780.g31203 ⟨a31202, a30956, trivial, trivial⟩

theorem a31204 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0780.g31204 ⟨trivial, trivial, trivial, trivial⟩

theorem a31205 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0780.g31205 ⟨trivial, a31204, trivial⟩

theorem a31206 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0780.g31206 ⟨trivial, trivial, trivial, trivial⟩

theorem a31207 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0780.g31207 ⟨trivial, a31206, trivial⟩

theorem a31208 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0780.g31208 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31209 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0780.g31209 ⟨trivial, trivial, trivial, trivial, trivial, a31208, trivial⟩

theorem a31210 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0780.g31210 ⟨a31209, a31207, trivial, trivial⟩

theorem a31211 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0780.g31211 ⟨a31210, trivial⟩

theorem a31212 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0780.g31212 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31213 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0780.g31213 ⟨a31212, trivial⟩

theorem a31214 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0780.g31214 ⟨trivial, trivial, trivial, trivial, trivial, a31213, trivial⟩

theorem a31215 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0780.g31215 ⟨a31214, a31211, trivial⟩

theorem a31216 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0780.g31216 ⟨trivial, trivial, trivial⟩

theorem a31217 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0780.g31217 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31218 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0780.g31218 ⟨a31217, trivial, trivial, trivial⟩

theorem a31219 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0780.g31219 ⟨a31218, trivial⟩

theorem a31220 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0780.g31220 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31221 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0780.g31221 ⟨a31220, trivial⟩

theorem a31222 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0780.g31222 ⟨trivial, trivial, trivial, trivial, trivial, a31221, trivial⟩

theorem a31223 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0780.g31223 ⟨a31222, trivial, a31219, trivial⟩

theorem a31224 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0780.g31224 ⟨trivial, a31223, trivial⟩

theorem a31225 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0780.g31225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31226 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0780.g31226 ⟨a31225, trivial⟩

theorem a31227 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0780.g31227 ⟨trivial, trivial, a31226, trivial⟩

theorem a31228 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0780.g31228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31229 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0780.g31229 ⟨trivial, a31228, trivial⟩

theorem a31230 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0780.g31230 ⟨trivial, a31229, trivial, trivial, trivial, trivial, a31227, trivial⟩

theorem a31231 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0780.g31231 ⟨a31230, a31224, trivial, a31216, trivial, trivial, a31215, trivial⟩

theorem a31232 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0780.g31232 ⟨a31231, a31205, trivial, trivial⟩

theorem a31233 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0780.g31233 ⟨trivial, trivial, trivial⟩

theorem a31234 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0780.g31234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31235 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0780.g31235 ⟨a31234, trivial, trivial, trivial⟩

theorem a31236 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0780.g31236 ⟨trivial, a31235, trivial⟩

theorem a31237 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0780.g31237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31238 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0780.g31238 ⟨a31237, trivial, trivial, trivial, trivial⟩

theorem a31239 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0780.g31239 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31240 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0781.g31240 ⟨a31239, a31238, trivial⟩

theorem a31241 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0781.g31241 ⟨trivial, trivial, trivial, trivial⟩

theorem a31242 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31242 ⟨trivial, a31241, trivial⟩

theorem a31243 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0781.g31243 ⟨trivial, trivial, trivial, trivial⟩

theorem a31244 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0781.g31244 ⟨trivial, trivial, trivial, trivial, trivial, a31243, trivial⟩

theorem a31245 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0781.g31245 ⟨a31244, a31242, trivial, trivial, trivial, a31240, trivial⟩

theorem a31246 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0781.g31246 ⟨a31245, a31236, trivial⟩

theorem a31247 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31247 ⟨trivial, a31246, trivial⟩

theorem a31248 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0781.g31248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31249 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0781.g31249 ⟨a31248, trivial, trivial, trivial, trivial⟩

theorem a31250 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31250 ⟨trivial, a31249, trivial⟩

theorem a31251 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0781.g31251 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31252 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31252 ⟨trivial, a31251, trivial⟩

theorem a31253 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0781.g31253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31252, trivial⟩

theorem a31254 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0781.g31254 ⟨a31253, a31250, trivial⟩

theorem a31255 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0781.g31255 ⟨trivial, trivial, trivial⟩

theorem a31256 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0781.g31256 ⟨trivial, trivial, trivial⟩

theorem a31257 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31257 ⟨trivial, a31256, trivial⟩

theorem a31258 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0781.g31258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31259 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0781.g31259 ⟨a31258, a31257, a31255, trivial⟩

theorem a31260 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31260 ⟨trivial, a31259, trivial⟩

theorem a31261 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0781.g31261 ⟨trivial, trivial, trivial, trivial⟩

theorem a31262 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0781.g31262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31263 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31263 ⟨trivial, a31262, trivial⟩

theorem a31264 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0781.g31264 ⟨trivial, a31263, trivial, trivial, trivial, trivial, a31261, trivial⟩

theorem a31265 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0781.g31265 ⟨a31264, a31260, trivial, trivial, trivial, a31254, trivial⟩

theorem a31266 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0781.g31266 ⟨a31265, a31247, trivial, trivial, trivial⟩

theorem a31267 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0781.g31267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31268 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31268 ⟨trivial, a31267, trivial⟩

theorem a31269 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0781.g31269 ⟨a31268, a31266, trivial⟩

theorem a31270 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0781.g31270 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31271 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31271 ⟨trivial, a31270, trivial⟩

theorem a31272 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31272 ⟨trivial, a31271, trivial⟩

theorem a31273 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0781.g31273 ⟨a31272, a31269, trivial⟩

theorem a31274 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0781.g31274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31275 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0781.g31275 ⟨a31274, trivial, trivial⟩

theorem a31276 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0781.g31276 ⟨trivial, a31275, trivial⟩

theorem a31277 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0781.g31277 ⟨trivial, a31276, trivial, trivial⟩

theorem a31278 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0781.g31278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31279 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0781.g31279 ⟨trivial, trivial, trivial, a31278, trivial⟩

theorem a31280 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0782.g31280 ⟨a31279, trivial, trivial⟩

theorem a31281 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0782.g31281 ⟨trivial, trivial, trivial⟩

theorem a31282 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0782.g31282 ⟨a31281, a31280, trivial⟩

theorem a31283 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0782.g31283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31284 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31284 ⟨trivial, a31283, trivial⟩

theorem a31285 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0782.g31285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31286 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0782.g31286 ⟨a31285, a31284, trivial, trivial⟩

theorem a31287 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0782.g31287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31288 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0782.g31288 ⟨a31287, a31286, trivial⟩

theorem a31289 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0782.g31289 ⟨trivial, trivial, trivial, trivial⟩

theorem a31290 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0782.g31290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31289, trivial⟩

theorem a31291 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0782.g31291 ⟨a31290, trivial, trivial, trivial, a31288, trivial⟩

theorem a31292 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0782.g31292 ⟨a31291, a31282, trivial⟩

theorem a31293 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31293 ⟨trivial, a31292, trivial⟩

theorem a31294 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0782.g31294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31295 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31295 ⟨trivial, a31294, trivial⟩

theorem a31296 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0782.g31296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31297 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0782.g31297 ⟨trivial, trivial, trivial, trivial, trivial, a31296, trivial⟩

theorem a31298 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0782.g31298 ⟨a31297, a31295, trivial, trivial⟩

theorem a31299 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31299 ⟨trivial, a31298, trivial⟩

theorem a31300 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0782.g31300 ⟨trivial, trivial, trivial⟩

theorem a31301 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0782.g31301 ⟨trivial, a31300, trivial, trivial, trivial⟩

theorem a31302 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31302 ⟨trivial, a31301, trivial⟩

theorem a31303 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0782.g31303 ⟨trivial, trivial, trivial, trivial⟩

theorem a31304 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31304 ⟨trivial, a31303, trivial⟩

theorem a31305 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0782.g31305 ⟨trivial, a31304, trivial, trivial, trivial, trivial, a31302, trivial⟩

theorem a31306 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0782.g31306 ⟨a31305, a31299, trivial⟩

theorem a31307 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0782.g31307 ⟨trivial, trivial, trivial, trivial⟩

theorem a31308 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31308 ⟨trivial, a31307, trivial⟩

theorem a31309 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0782.g31309 ⟨trivial, a31308, trivial, trivial⟩

theorem a31310 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0782.g31310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31311 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0782.g31311 ⟨a31310, trivial, trivial, trivial⟩

theorem a31312 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31312 ⟨trivial, a31311, trivial⟩

theorem a31313 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0782.g31313 ⟨trivial, trivial, trivial⟩

theorem a31314 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31314 ⟨trivial, a31313, trivial⟩

theorem a31315 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0782.g31315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31316 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31316 ⟨trivial, a31315, trivial⟩

theorem a31317 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0782.g31317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31316, trivial⟩

theorem a31318 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0782.g31318 ⟨a31317, a31314, a31312, trivial⟩

theorem a31319 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0782.g31319 ⟨trivial, a31318, trivial⟩

theorem a31320 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0783.g31320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31321 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31321 ⟨trivial, a31320, trivial⟩

theorem a31322 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0783.g31322 ⟨trivial, trivial, trivial⟩

theorem a31323 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0783.g31323 ⟨trivial, a31322, a31321, trivial⟩

theorem a31324 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0783.g31324 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31325 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31325 ⟨trivial, a31324, trivial⟩

theorem a31326 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0783.g31326 ⟨trivial, a31325, trivial, trivial, trivial, trivial, trivial, a31323, trivial⟩

theorem a31327 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0783.g31327 ⟨a31326, a31319, trivial, a31309, trivial, trivial, a31306, trivial⟩

theorem a31328 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0783.g31328 ⟨a31327, a31293, a31277, trivial, trivial⟩

theorem a31329 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0783.g31329 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31330 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31330 ⟨trivial, a31329, trivial⟩

theorem a31331 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0783.g31331 ⟨a31330, a31328, trivial⟩

theorem a31332 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0783.g31332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31333 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0783.g31333 ⟨a31332, trivial, trivial⟩

theorem a31334 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31334 ⟨trivial, a31333, trivial⟩

theorem a31335 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0783.g31335 ⟨trivial, trivial, trivial⟩

theorem a31336 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 254 Block0783.g31336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a31335, trivial⟩

theorem a31337 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0783.g31337 ⟨a31336, a31334, trivial, trivial, trivial⟩

theorem a31338 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0783.g31338 ⟨trivial, trivial, trivial⟩

theorem a31339 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0783.g31339 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31340 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0783.g31340 ⟨a31339, trivial, a31338, trivial⟩

theorem a31341 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31341 ⟨trivial, a31340, trivial⟩

theorem a31342 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0783.g31342 ⟨trivial, trivial, trivial, trivial⟩

theorem a31343 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0783.g31343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31344 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31344 ⟨trivial, a31343, trivial⟩

theorem a31345 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0783.g31345 ⟨trivial, a31344, trivial, trivial, trivial, trivial, a31342, trivial⟩

theorem a31346 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0783.g31346 ⟨a31345, a31341, trivial, trivial, trivial, trivial⟩

theorem a31347 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31347 ⟨trivial, a31346, trivial⟩

theorem a31348 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31348 ⟨trivial, a31347, trivial⟩

theorem a31349 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0783.g31349 ⟨trivial, trivial, trivial, trivial⟩

theorem a31350 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31350 ⟨trivial, a31349, trivial⟩

theorem a31351 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0783.g31351 ⟨trivial, trivial, trivial⟩

theorem a31352 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0783.g31352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31351, trivial⟩

theorem a31353 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0783.g31353 ⟨a31352, a31350, trivial⟩

theorem a31354 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31354 ⟨trivial, a31353, trivial⟩

theorem a31355 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0783.g31355 ⟨trivial, trivial, trivial⟩

theorem a31356 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0783.g31356 ⟨trivial, trivial, trivial, trivial⟩

theorem a31357 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0783.g31357 ⟨trivial, a31356, trivial⟩

theorem a31358 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0783.g31358 ⟨trivial, a31357, trivial, trivial, trivial, trivial, trivial, a31355, trivial⟩

theorem a31359 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 1, 0, 0, 3, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0783.g31359 ⟨a31358, a31354, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
