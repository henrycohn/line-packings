module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0780
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0781
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0782
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0783
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0193
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0194

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a31200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0780.g31200 ⟨a31199, a31198, trivial, trivial⟩

theorem a31201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31201 ⟨trivial, a31200, trivial⟩

theorem a31202 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31202 ⟨trivial, a31201, trivial⟩

theorem a31203 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0780.g31203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31204 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31204 ⟨trivial, a31203, trivial⟩

theorem a31205 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31205 ⟨trivial, a31204, trivial⟩

theorem a31206 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0780.g31206 ⟨trivial, trivial, a31205, trivial, trivial, trivial, trivial, trivial⟩

theorem a31207 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0780.g31207 ⟨a31206, a31202, trivial, trivial⟩

theorem a31208 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31208 ⟨trivial, a31207, trivial⟩

theorem a31209 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0780.g31209 ⟨a31208, a31195, trivial⟩

theorem a31210 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0780.g31210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31211 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0780.g31211 ⟨a31210, trivial, trivial, trivial⟩

theorem a31212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0780.g31212 ⟨trivial, trivial, trivial, trivial⟩

theorem a31213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31213 ⟨trivial, a31212, trivial⟩

theorem a31214 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31214 ⟨trivial, a31213, trivial⟩

theorem a31215 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0780.g31215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31216 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0780.g31216 ⟨a31215, a31214, trivial, trivial⟩

theorem a31217 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31217 ⟨trivial, a31216, trivial⟩

theorem a31218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0780.g31218 ⟨trivial, a31217, trivial, a31211, trivial⟩

theorem a31219 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0780.g31219 ⟨trivial, trivial, trivial, trivial⟩

theorem a31220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31220 ⟨trivial, a31219, trivial⟩

theorem a31221 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31221 ⟨trivial, a31220, trivial⟩

theorem a31222 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0780.g31222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31223 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0780.g31223 ⟨a31222, a31221, trivial, trivial⟩

theorem a31224 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31224 ⟨trivial, a31223, trivial⟩

theorem a31225 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0780.g31225 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31226 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0780.g31226 ⟨a31225, a31224, a31218, trivial⟩

theorem a31227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0780.g31227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0780.g31228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31229 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31229 ⟨trivial, a31228, trivial⟩

theorem a31230 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0780.g31230 ⟨trivial, a31229, trivial, trivial, trivial⟩

theorem a31231 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0780.g31231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31232 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31232 ⟨trivial, a31231, trivial⟩

theorem a31233 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0780.g31233 ⟨trivial, a31232, trivial, a31230, trivial⟩

theorem a31234 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0780.g31234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31235 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0780.g31235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31236 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0780.g31236 ⟨a31235, trivial, trivial, trivial⟩

theorem a31237 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0780.g31237 ⟨trivial, a31236, trivial⟩

theorem a31238 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0780.g31238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31239 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0780.g31239 ⟨a31238, a31237, a31234, a31233, trivial, trivial, trivial, a31227, trivial⟩

theorem a31240 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0781.g31240 ⟨a31239, a31226, trivial, trivial⟩

theorem a31241 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0781.g31241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0781.g31242 ⟨a31241, trivial, trivial⟩

theorem a31243 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31243 ⟨trivial, a31242, trivial⟩

theorem a31244 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0781.g31244 ⟨trivial, a31243, trivial, trivial⟩

theorem a31245 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0781.g31245 ⟨trivial, trivial, trivial, trivial⟩

theorem a31246 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0781.g31246 ⟨a31245, trivial, a31244, trivial⟩

theorem a31247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0781.g31247 ⟨trivial, trivial, trivial⟩

theorem a31248 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31248 ⟨trivial, a31247, trivial⟩

theorem a31249 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0781.g31249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31250 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0781.g31250 ⟨a31249, a31248, trivial, trivial⟩

theorem a31251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0781.g31251 ⟨trivial, trivial, a31250, trivial⟩

theorem a31252 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0781.g31252 ⟨trivial, trivial, trivial, trivial⟩

theorem a31253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31253 ⟨trivial, a31252, trivial⟩

theorem a31254 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31254 ⟨trivial, a31253, trivial⟩

theorem a31255 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0781.g31255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31256 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0781.g31256 ⟨a31255, a31254, trivial, trivial⟩

theorem a31257 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31257 ⟨trivial, a31256, trivial⟩

theorem a31258 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0781.g31258 ⟨trivial, a31257, a31251, trivial⟩

theorem a31259 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0781.g31259 ⟨trivial, trivial, trivial, trivial⟩

theorem a31260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0781.g31260 ⟨trivial, trivial, trivial, trivial⟩

theorem a31261 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31261 ⟨trivial, a31260, trivial⟩

theorem a31262 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0781.g31262 ⟨trivial, a31261, trivial, a31259, trivial⟩

theorem a31263 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0781.g31263 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31264 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0781.g31264 ⟨a31263, a31262, trivial⟩

theorem a31265 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0781.g31265 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31266 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0781.g31266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31267 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0781.g31267 ⟨a31266, trivial, trivial, a31265, trivial⟩

theorem a31268 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0781.g31268 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31269 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0781.g31269 ⟨trivial, trivial, a31268, trivial⟩

theorem a31270 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0781.g31270 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31271 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0781.g31271 ⟨trivial, trivial, trivial, trivial⟩

theorem a31272 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31272 ⟨trivial, a31271, trivial⟩

theorem a31273 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0781.g31273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31274 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0781.g31274 ⟨a31273, a31272, a31270, a31269, trivial, trivial, trivial, a31267, trivial⟩

theorem a31275 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0781.g31275 ⟨a31274, a31264, trivial, trivial⟩

theorem a31276 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0781.g31276 ⟨trivial, a31275, trivial⟩

theorem a31277 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0781.g31277 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31278 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0781.g31278 ⟨a31277, trivial, trivial, trivial, trivial⟩

theorem a31279 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0781.g31279 ⟨trivial, trivial, trivial, trivial⟩

theorem a31280 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0782.g31280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31281 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31281 ⟨trivial, a31280, trivial⟩

theorem a31282 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0782.g31282 ⟨trivial, a31281, a31279, trivial⟩

theorem a31283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0782.g31283 ⟨trivial, trivial, trivial, trivial⟩

theorem a31284 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31284 ⟨trivial, a31283, trivial⟩

theorem a31285 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0782.g31285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31286 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0782.g31286 ⟨a31285, a31284, trivial, trivial, trivial⟩

theorem a31287 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31287 ⟨trivial, a31286, trivial⟩

theorem a31288 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0782.g31288 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31289 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0782.g31289 ⟨a31288, a31287, trivial, a31282, trivial, trivial, trivial, a31278, trivial⟩

theorem a31290 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0782.g31290 ⟨a31289, a31276, a31258, trivial, trivial⟩

theorem a31291 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0782.g31291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31292 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31292 ⟨trivial, a31291, trivial⟩

theorem a31293 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0782.g31293 ⟨a31292, a31290, trivial⟩

theorem a31294 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0782.g31294 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31295 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0782.g31295 ⟨trivial, trivial, trivial, trivial⟩

theorem a31296 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31296 ⟨trivial, a31295, trivial⟩

theorem a31297 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0782.g31297 ⟨trivial, a31296, a31294, trivial, trivial⟩

theorem a31298 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0782.g31298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31299 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0782.g31299 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31300 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0782.g31300 ⟨trivial, trivial, trivial, trivial⟩

theorem a31301 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0782.g31301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31302 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0782.g31302 ⟨a31301, trivial, a31300, trivial, trivial⟩

theorem a31303 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31303 ⟨trivial, a31302, trivial⟩

theorem a31304 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 21 Block0782.g31304 ⟨trivial, a31303, trivial, a31299, trivial, trivial⟩

theorem a31305 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31305 ⟨trivial, a31304, trivial⟩

theorem a31306 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0782.g31306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31307 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0782.g31307 ⟨a31306, a31305, trivial, a31298, trivial, trivial, a31297, trivial⟩

theorem a31308 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0782.g31308 ⟨a31307, a31293, a31246, trivial, trivial, a31240, trivial⟩

theorem a31309 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0782.g31309 ⟨a31308, a31209, a31034, trivial⟩

theorem a31310 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0782.g31310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0782.g31311 ⟨a31310, trivial, trivial⟩

theorem a31312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0782.g31312 ⟨trivial, trivial, trivial⟩

theorem a31313 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31313 ⟨trivial, a31312, trivial⟩

theorem a31314 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0782.g31314 ⟨trivial, a31313, trivial, trivial⟩

theorem a31315 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31315 ⟨trivial, a31314, trivial⟩

theorem a31316 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0782.g31316 ⟨trivial, a31315, trivial⟩

theorem a31317 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0782.g31317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31318 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0782.g31318 ⟨a31317, trivial, trivial⟩

theorem a31319 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0782.g31319 ⟨a31318, trivial⟩

theorem a31320 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0783.g31320 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0783.g31321 ⟨a31320, a31319, a31316, trivial, trivial, a31311, trivial⟩

theorem a31322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0783.g31322 ⟨a31321, trivial, trivial⟩

theorem a31323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0783.g31323 ⟨trivial, trivial, trivial, trivial⟩

theorem a31324 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0783.g31324 ⟨trivial, trivial, trivial, trivial, a31323, trivial⟩

theorem a31325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0783.g31325 ⟨a31324, a31322, trivial⟩

theorem a31326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0783.g31326 ⟨trivial, trivial, trivial, trivial⟩

theorem a31327 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0783.g31327 ⟨trivial, a31326, trivial⟩

theorem a31328 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0783.g31328 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31329 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0783.g31329 ⟨a31328, a31327, trivial, trivial⟩

theorem a31330 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0783.g31330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31331 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0783.g31331 ⟨a31330, a31329, trivial⟩

theorem a31332 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0783.g31332 ⟨trivial, a31331, trivial⟩

theorem a31333 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0783.g31333 ⟨a31332, trivial⟩

theorem a31334 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0783.g31334 ⟨trivial, trivial, trivial, trivial⟩

theorem a31335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0783.g31335 ⟨a31334, trivial⟩

theorem a31336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0783.g31336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31337 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0783.g31337 ⟨a31336, a31335, trivial, trivial⟩

theorem a31338 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0783.g31338 ⟨trivial, a31337, trivial⟩

theorem a31339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0783.g31339 ⟨trivial, trivial, trivial, trivial⟩

theorem a31340 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0783.g31340 ⟨a31339, trivial⟩

theorem a31341 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0783.g31341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31342 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0783.g31342 ⟨a31341, a31340, trivial, trivial⟩

theorem a31343 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0783.g31343 ⟨trivial, a31342, trivial⟩

theorem a31344 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0783.g31344 ⟨trivial, a31343, trivial⟩

theorem a31345 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0783.g31345 ⟨trivial, a31344, a31338, trivial⟩

theorem a31346 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0783.g31346 ⟨a31345, a31333, a31325, trivial⟩

theorem a31347 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0783.g31347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31348 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0783.g31348 ⟨a31347, trivial, trivial⟩

theorem a31349 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0783.g31349 ⟨trivial, trivial, trivial⟩

theorem a31350 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0783.g31350 ⟨trivial, trivial, trivial⟩

theorem a31351 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0783.g31351 ⟨trivial, trivial, a31350, trivial⟩

theorem a31352 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0783.g31352 ⟨trivial, trivial, trivial⟩

theorem a31353 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0783.g31353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31354 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0783.g31354 ⟨trivial, trivial, trivial, trivial, trivial, a31353, trivial⟩

theorem a31355 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0783.g31355 ⟨a31354, a31352, trivial, trivial, trivial, a31351, trivial⟩

theorem a31356 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0783.g31356 ⟨a31355, a31349, a31348, trivial⟩

theorem a31357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0783.g31357 ⟨trivial, a31356, trivial⟩

theorem a31358 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0783.g31358 ⟨trivial, trivial, trivial, trivial⟩

theorem a31359 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0783.g31359 ⟨a31358, a31357, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
