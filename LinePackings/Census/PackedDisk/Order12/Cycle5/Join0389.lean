module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1556
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1557
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1558
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1559
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0383
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0385
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0387
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0388

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a62240 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62240 ⟨trivial, a62239, trivial⟩

theorem a62241 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1556.g62241 ⟨trivial, trivial, trivial⟩

theorem a62242 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1556.g62242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62243 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1556.g62243 ⟨a62242, trivial, a62241, trivial⟩

theorem a62244 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62244 ⟨trivial, a62243, trivial⟩

theorem a62245 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1556.g62245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62246 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1556.g62246 ⟨a62245, a62244, a62240, trivial, trivial, trivial, a62237, trivial⟩

theorem a62247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1556.g62247 ⟨a62246, a62234, a62218, trivial, trivial⟩

theorem a62248 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1556.g62248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62249 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62249 ⟨trivial, a62248, trivial⟩

theorem a62250 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1556.g62250 ⟨a62249, a62247, trivial⟩

theorem a62251 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1556.g62251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62252 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1556.g62252 ⟨trivial, trivial, trivial⟩

theorem a62253 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62253 ⟨trivial, a62252, trivial⟩

theorem a62254 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1556.g62254 ⟨trivial, a62253, trivial, trivial, trivial⟩

theorem a62255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1556.g62255 ⟨trivial, trivial, trivial, trivial⟩

theorem a62256 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62256 ⟨trivial, a62255, trivial⟩

theorem a62257 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62257 ⟨trivial, a62256, trivial⟩

theorem a62258 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62258 ⟨trivial, a62257, trivial⟩

theorem a62259 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1556.g62259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62260 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1556.g62260 ⟨a62259, a62258, trivial⟩

theorem a62261 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62261 ⟨trivial, a62260, trivial⟩

theorem a62262 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1556.g62262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62263 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1556.g62263 ⟨a62262, a62261, a62254, a62251, trivial, trivial⟩

theorem a62264 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1556.g62264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62265 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1556.g62265 ⟨trivial, trivial, a62264, trivial⟩

theorem a62266 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1556.g62266 ⟨trivial, trivial, trivial⟩

theorem a62267 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1556.g62267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62268 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1556.g62268 ⟨a62267, trivial, a62266, trivial⟩

theorem a62269 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62269 ⟨trivial, a62268, trivial⟩

theorem a62270 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1556.g62270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62271 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1556.g62271 ⟨a62270, a62269, trivial, trivial, trivial, trivial⟩

theorem a62272 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62272 ⟨trivial, a62271, trivial⟩

theorem a62273 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1556.g62273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62274 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1556.g62274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62275 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1556.g62275 ⟨trivial, a62274, trivial⟩

theorem a62276 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1556.g62276 ⟨trivial, a62275, trivial, trivial, trivial, trivial, trivial, a62273, trivial⟩

theorem a62277 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1556.g62277 ⟨a62276, a62272, a62265, trivial, trivial, a62263, trivial⟩

theorem a62278 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1556.g62278 ⟨a62277, a62250, a62207, trivial⟩

theorem a62279 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1556.g62279 ⟨trivial, trivial, trivial⟩

theorem a62280 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62280 ⟨trivial, a62279, trivial⟩

theorem a62281 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1557.g62281 ⟨trivial, a62280, trivial, trivial, trivial⟩

theorem a62282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1557.g62282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62283 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62283 ⟨trivial, a62282, trivial⟩

theorem a62284 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1557.g62284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62285 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1557.g62285 ⟨a62284, a62283, a62281, trivial⟩

theorem a62286 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62286 ⟨trivial, a62285, trivial⟩

theorem a62287 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1557.g62287 ⟨a62286, a62278, trivial⟩

theorem a62288 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1557.g62288 ⟨trivial, trivial, trivial⟩

theorem a62289 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1557.g62289 ⟨trivial, trivial, a62288, trivial⟩

theorem a62290 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1557.g62290 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62291 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1557.g62291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62292 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1557.g62292 ⟨a62291, a62290, trivial⟩

theorem a62293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62293 ⟨trivial, a62292, trivial⟩

theorem a62294 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62294 ⟨trivial, a62293, trivial⟩

theorem a62295 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1557.g62295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62296 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1557.g62296 ⟨a62295, a62294, trivial⟩

theorem a62297 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62297 ⟨trivial, a62296, trivial⟩

theorem a62298 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1557.g62298 ⟨trivial, trivial, trivial⟩

theorem a62299 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1557.g62299 ⟨trivial, trivial, trivial, trivial⟩

theorem a62300 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62300 ⟨trivial, a62299, trivial⟩

theorem a62301 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1557.g62301 ⟨trivial, a62300, trivial, trivial, trivial, trivial, trivial, a62298, trivial⟩

theorem a62302 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1557.g62302 ⟨a62301, a62297, a62289, trivial, trivial⟩

theorem a62303 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1557.g62303 ⟨trivial, trivial, trivial, trivial⟩

theorem a62304 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1557.g62304 ⟨trivial, trivial, trivial⟩

theorem a62305 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62305 ⟨trivial, a62304, trivial⟩

theorem a62306 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62306 ⟨trivial, a62305, trivial⟩

theorem a62307 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1557.g62307 ⟨trivial, a62306, trivial, trivial⟩

theorem a62308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1557.g62308 ⟨trivial, trivial, trivial⟩

theorem a62309 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62309 ⟨trivial, a62308, trivial⟩

theorem a62310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62310 ⟨trivial, a62309, trivial⟩

theorem a62311 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62311 ⟨trivial, a62310, trivial⟩

theorem a62312 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1557.g62312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62313 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1557.g62313 ⟨a62312, a62311, a62307, trivial, trivial⟩

theorem a62314 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62314 ⟨trivial, a62313, trivial⟩

theorem a62315 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1557.g62315 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62316 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1557.g62316 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62317 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1557.g62317 ⟨trivial, a62316, trivial⟩

theorem a62318 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1557.g62318 ⟨trivial, a62317, trivial, trivial, trivial, trivial, trivial, a62315, trivial⟩

theorem a62319 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1557.g62319 ⟨a62318, a62314, a62303, trivial, a62302, trivial⟩

theorem a62320 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1558.g62320 ⟨trivial, trivial, trivial⟩

theorem a62321 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1558.g62321 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1558.g62322 ⟨trivial, trivial, trivial⟩

theorem a62323 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1558.g62323 ⟨trivial, trivial, a62322, trivial⟩

theorem a62324 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1558.g62324 ⟨trivial, trivial, trivial, trivial⟩

theorem a62325 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62325 ⟨trivial, a62324, trivial⟩

theorem a62326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1558.g62326 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62327 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1558.g62327 ⟨a62326, a62325, trivial⟩

theorem a62328 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1558.g62328 ⟨trivial, trivial, trivial⟩

theorem a62329 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62329 ⟨trivial, a62328, trivial⟩

theorem a62330 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1558.g62330 ⟨trivial, a62329, trivial, trivial⟩

theorem a62331 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1558.g62331 ⟨trivial, trivial, trivial, trivial⟩

theorem a62332 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1558.g62332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a62331, trivial⟩

theorem a62333 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1558.g62333 ⟨a62332, a62330, a62327, trivial⟩

theorem a62334 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62334 ⟨trivial, a62333, trivial⟩

theorem a62335 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1558.g62335 ⟨trivial, trivial, trivial, trivial⟩

theorem a62336 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1558.g62336 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62337 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62337 ⟨trivial, a62336, trivial⟩

theorem a62338 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1558.g62338 ⟨trivial, a62337, trivial, trivial, trivial, trivial, trivial, a62335, trivial⟩

theorem a62339 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1558.g62339 ⟨a62338, a62334, a62323, a62321, trivial, trivial⟩

theorem a62340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1558.g62340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62341 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1558.g62341 ⟨trivial, trivial, a62340, trivial⟩

theorem a62342 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1558.g62342 ⟨trivial, trivial, trivial, trivial⟩

theorem a62343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1558.g62343 ⟨trivial, trivial, trivial⟩

theorem a62344 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1558.g62344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62345 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1558.g62345 ⟨a62344, trivial, a62343, trivial⟩

theorem a62346 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62346 ⟨trivial, a62345, trivial⟩

theorem a62347 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1558.g62347 ⟨trivial, a62346, trivial, trivial⟩

theorem a62348 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1558.g62348 ⟨trivial, trivial, trivial⟩

theorem a62349 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62349 ⟨trivial, a62348, trivial⟩

theorem a62350 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1558.g62350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62351 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1558.g62351 ⟨a62350, trivial, a62349, trivial⟩

theorem a62352 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62352 ⟨trivial, a62351, trivial⟩

theorem a62353 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1558.g62353 ⟨trivial, trivial, trivial, trivial⟩

theorem a62354 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 223 Block1558.g62354 ⟨trivial, trivial, a62353, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62355 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1558.g62355 ⟨a62354, a62352, a62347, a62342, trivial, trivial⟩

theorem a62356 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62356 ⟨trivial, a62355, trivial⟩

theorem a62357 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1558.g62357 ⟨trivial, trivial, trivial, trivial⟩

theorem a62358 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1558.g62358 ⟨trivial, a62357, trivial⟩

theorem a62359 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1558.g62359 ⟨trivial, a62358, trivial, trivial, trivial, trivial, trivial⟩

theorem a62360 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1559.g62360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62361 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62361 ⟨trivial, a62360, trivial⟩

theorem a62362 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1559.g62362 ⟨trivial, a62361, trivial, trivial, trivial, trivial, a62359, trivial⟩

theorem a62363 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1559.g62363 ⟨a62362, a62356, a62341, a62339, trivial⟩

theorem a62364 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1559.g62364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62365 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62365 ⟨trivial, a62364, trivial⟩

theorem a62366 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1559.g62366 ⟨a62365, a62363, trivial⟩

theorem a62367 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1559.g62367 ⟨trivial, trivial, trivial, trivial⟩

theorem a62368 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62368 ⟨trivial, a62367, trivial⟩

theorem a62369 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1559.g62369 ⟨trivial, a62368, trivial, trivial, trivial, trivial⟩

theorem a62370 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1559.g62370 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62371 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62371 ⟨trivial, a62370, trivial⟩

theorem a62372 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1559.g62372 ⟨trivial, a62371, trivial, trivial, trivial, a62369, trivial⟩

theorem a62373 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1559.g62373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62374 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62374 ⟨trivial, a62373, trivial⟩

theorem a62375 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1559.g62375 ⟨trivial, a62374, trivial, trivial, trivial, trivial, trivial⟩

theorem a62376 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1559.g62376 ⟨trivial, trivial, trivial, trivial⟩

theorem a62377 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1559.g62377 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62378 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62378 ⟨trivial, a62377, trivial⟩

theorem a62379 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 39 Block1559.g62379 ⟨trivial, a62378, a62376, trivial, trivial, trivial, trivial⟩

theorem a62380 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62380 ⟨trivial, a62379, trivial⟩

theorem a62381 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1559.g62381 ⟨trivial, a62380, trivial, trivial, a62375, trivial⟩

theorem a62382 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62382 ⟨trivial, a62381, trivial⟩

theorem a62383 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1559.g62383 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62384 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1559.g62384 ⟨a62383, trivial⟩

theorem a62385 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 63 Block1559.g62385 ⟨a62384, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62386 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1559.g62386 ⟨a62385, a62382, trivial, trivial, trivial, trivial, trivial, a62372, trivial⟩

theorem a62387 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1559.g62387 ⟨a62386, a62366, a62320, trivial, trivial, trivial, trivial, a62319, trivial⟩

theorem a62388 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1559.g62388 ⟨a62387, a62287, a62133, trivial, trivial, trivial, a62131, trivial⟩

theorem a62389 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1559.g62389 ⟨a62388, a62015, a61622, trivial, a61618, trivial⟩

theorem a62390 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1559.g62390 ⟨a62389, a61327, trivial⟩

theorem a62391 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1559.g62391 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1559.g62392 ⟨a62391, trivial, trivial⟩

theorem a62393 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62393 ⟨trivial, a62392, trivial⟩

theorem a62394 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1559.g62394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62395 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1559.g62395 ⟨a62394, trivial, trivial, trivial, trivial, trivial⟩

theorem a62396 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1559.g62396 ⟨a62395, a62393, trivial⟩

theorem a62397 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62397 ⟨trivial, a62396, trivial⟩

theorem a62398 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1559.g62398 ⟨trivial, trivial, trivial, trivial⟩

theorem a62399 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1559.g62399 ⟨trivial, a62398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
