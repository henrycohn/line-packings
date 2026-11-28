module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1656
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1657
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1658
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1659
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0413

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a66240 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1656.g66240 ⟨a66239, a66235, trivial⟩

theorem a66241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66241 ⟨trivial, trivial, trivial, trivial⟩

theorem a66242 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1656.g66242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66243 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1656.g66243 ⟨trivial, trivial, trivial, a66242, trivial⟩

theorem a66244 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1656.g66244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66245 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1656.g66245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66246 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1656.g66246 ⟨a66245, trivial, trivial, trivial⟩

theorem a66247 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66247 ⟨trivial, a66246, trivial⟩

theorem a66248 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1656.g66248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1656.g66249 ⟨a66248, a66247, a66244, a66243, trivial, trivial, trivial, a66241, trivial⟩

theorem a66250 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1656.g66250 ⟨a66249, trivial, trivial⟩

theorem a66251 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66251 ⟨trivial, trivial, trivial, trivial⟩

theorem a66252 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66252 ⟨trivial, a66251, trivial⟩

theorem a66253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1656.g66253 ⟨trivial, a66252, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1656.g66254 ⟨a66253, trivial, trivial⟩

theorem a66255 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66255 ⟨trivial, a66254, trivial⟩

theorem a66256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66256 ⟨trivial, trivial, trivial, trivial⟩

theorem a66257 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66257 ⟨trivial, a66256, trivial⟩

theorem a66258 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1656.g66258 ⟨trivial, a66257, trivial, trivial⟩

theorem a66259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66259 ⟨trivial, trivial, trivial, trivial⟩

theorem a66260 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66260 ⟨trivial, a66259, trivial⟩

theorem a66261 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1656.g66261 ⟨trivial, a66260, trivial, trivial⟩

theorem a66262 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66262 ⟨trivial, a66261, trivial⟩

theorem a66263 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1656.g66263 ⟨trivial, a66262, trivial, trivial, trivial, trivial, a66258, trivial⟩

theorem a66264 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1656.g66264 ⟨a66263, a66255, a66250, trivial⟩

theorem a66265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66265 ⟨trivial, trivial, trivial, trivial⟩

theorem a66266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66266 ⟨trivial, a66265, trivial⟩

theorem a66267 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1656.g66267 ⟨trivial, a66266, trivial, trivial⟩

theorem a66268 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66268 ⟨trivial, a66267, trivial⟩

theorem a66269 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1656.g66269 ⟨trivial, trivial, a66268, trivial⟩

theorem a66270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66270 ⟨trivial, trivial, trivial, trivial⟩

theorem a66271 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1656.g66271 ⟨trivial, trivial, a66270, trivial⟩

theorem a66272 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1656.g66272 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66273 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1656.g66273 ⟨trivial, trivial, a66272, trivial⟩

theorem a66274 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1656.g66274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66275 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1656.g66275 ⟨trivial, trivial, a66274, a66273, trivial⟩

theorem a66276 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66276 ⟨trivial, trivial, trivial, trivial⟩

theorem a66277 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1656.g66277 ⟨trivial, trivial, trivial, trivial⟩

theorem a66278 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1656.g66278 ⟨trivial, a66277, trivial⟩

theorem a66279 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1656.g66279 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66280 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1657.g66280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a66279, trivial⟩

theorem a66281 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1657.g66281 ⟨a66280, a66278, a66276, trivial, trivial, trivial, trivial, a66275, trivial⟩

theorem a66282 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1657.g66282 ⟨a66281, a66271, trivial, trivial⟩

theorem a66283 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66283 ⟨trivial, a66282, trivial⟩

theorem a66284 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1657.g66284 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66285 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1657.g66285 ⟨a66284, trivial, trivial, trivial⟩

theorem a66286 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1657.g66286 ⟨trivial, trivial, trivial, trivial⟩

theorem a66287 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1657.g66287 ⟨trivial, trivial, trivial, trivial⟩

theorem a66288 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66288 ⟨trivial, a66287, trivial⟩

theorem a66289 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1657.g66289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66290 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1657.g66290 ⟨a66289, a66288, trivial, trivial, trivial⟩

theorem a66291 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66291 ⟨trivial, a66290, trivial⟩

theorem a66292 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1657.g66292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66293 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1657.g66293 ⟨a66292, a66291, trivial, a66286, trivial, trivial, trivial, a66285, trivial⟩

theorem a66294 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1657.g66294 ⟨a66293, a66283, trivial, trivial⟩

theorem a66295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1657.g66295 ⟨trivial, trivial, trivial, trivial⟩

theorem a66296 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1657.g66296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66297 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1657.g66297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66298 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block1657.g66298 ⟨a66297, trivial, trivial, trivial, trivial, trivial, trivial, a66296, trivial⟩

theorem a66299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1657.g66299 ⟨a66298, a66295, trivial, trivial⟩

theorem a66300 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66300 ⟨trivial, a66299, trivial⟩

theorem a66301 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1657.g66301 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66302 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1657.g66302 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66303 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66303 ⟨trivial, a66302, trivial⟩

theorem a66304 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1657.g66304 ⟨trivial, a66303, trivial, trivial, trivial, trivial, trivial, a66301, trivial⟩

theorem a66305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1657.g66305 ⟨a66304, a66300, trivial, trivial⟩

theorem a66306 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66306 ⟨trivial, a66305, trivial⟩

theorem a66307 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1657.g66307 ⟨trivial, trivial, trivial, trivial⟩

theorem a66308 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66308 ⟨trivial, a66307, trivial⟩

theorem a66309 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1657.g66309 ⟨trivial, a66308, trivial, trivial, trivial⟩

theorem a66310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1657.g66310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66311 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66311 ⟨trivial, a66310, trivial⟩

theorem a66312 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1657.g66312 ⟨trivial, a66311, trivial, trivial, trivial⟩

theorem a66313 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66313 ⟨trivial, a66312, trivial⟩

theorem a66314 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1657.g66314 ⟨trivial, a66313, trivial, trivial, trivial, a66309, trivial⟩

theorem a66315 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1657.g66315 ⟨a66314, a66306, a66294, trivial⟩

theorem a66316 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1657.g66316 ⟨trivial, trivial, trivial, trivial⟩

theorem a66317 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1657.g66317 ⟨trivial, a66316, trivial⟩

theorem a66318 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1657.g66318 ⟨a66317, a66315, trivial⟩

theorem a66319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1657.g66319 ⟨trivial, trivial, trivial, trivial⟩

theorem a66320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66320 ⟨trivial, a66319, trivial⟩

theorem a66321 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1658.g66321 ⟨trivial, a66320, trivial, trivial⟩

theorem a66322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1658.g66322 ⟨trivial, trivial, trivial, trivial⟩

theorem a66323 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66323 ⟨trivial, a66322, trivial⟩

theorem a66324 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1658.g66324 ⟨trivial, a66323, trivial, a66321, trivial⟩

theorem a66325 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1658.g66325 ⟨trivial, trivial, trivial, trivial⟩

theorem a66326 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1658.g66326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1658.g66327 ⟨a66326, trivial, trivial, trivial⟩

theorem a66328 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66328 ⟨trivial, a66327, trivial⟩

theorem a66329 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1658.g66329 ⟨trivial, a66328, trivial, trivial, trivial⟩

theorem a66330 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1658.g66330 ⟨trivial, trivial, trivial, trivial⟩

theorem a66331 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1658.g66331 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66332 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1658.g66332 ⟨a66331, trivial, trivial, trivial⟩

theorem a66333 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66333 ⟨trivial, a66332, trivial⟩

theorem a66334 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1658.g66334 ⟨trivial, a66333, a66330, trivial, trivial⟩

theorem a66335 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66335 ⟨trivial, a66334, trivial⟩

theorem a66336 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1658.g66336 ⟨trivial, a66335, trivial, a66329, trivial⟩

theorem a66337 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66337 ⟨trivial, a66336, trivial⟩

theorem a66338 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1658.g66338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66339 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1658.g66339 ⟨a66338, a66337, a66325, trivial, trivial, trivial, trivial, a66324, trivial⟩

theorem a66340 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1658.g66340 ⟨a66339, a66318, a66269, trivial, trivial, a66264, trivial⟩

theorem a66341 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1658.g66341 ⟨a66340, a66240, a66144, trivial⟩

theorem a66342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1658.g66342 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66343 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1658.g66343 ⟨a66342, trivial, trivial⟩

theorem a66344 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66344 ⟨trivial, a66343, trivial⟩

theorem a66345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1658.g66345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66346 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1658.g66346 ⟨a66345, trivial, trivial⟩

theorem a66347 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66347 ⟨trivial, a66346, trivial⟩

theorem a66348 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66348 ⟨trivial, a66347, trivial⟩

theorem a66349 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1658.g66349 ⟨trivial, trivial, trivial, trivial⟩

theorem a66350 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66350 ⟨trivial, a66349, trivial⟩

theorem a66351 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1658.g66351 ⟨trivial, a66350, trivial, trivial, trivial, trivial, trivial⟩

theorem a66352 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1658.g66352 ⟨a66351, a66348, a66344, trivial⟩

theorem a66353 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1658.g66353 ⟨a66352, trivial⟩

theorem a66354 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1658.g66354 ⟨a66353, a66341, trivial⟩

theorem a66355 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1658.g66355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66356 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1658.g66356 ⟨a66355, trivial, trivial, trivial⟩

theorem a66357 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1658.g66357 ⟨trivial, a66356, trivial⟩

theorem a66358 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1658.g66358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66359 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1658.g66359 ⟨a66358, a66357, trivial, trivial, trivial, trivial⟩

theorem a66360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1659.g66360 ⟨a66359, trivial, trivial⟩

theorem a66361 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1659.g66361 ⟨trivial, trivial, trivial, trivial⟩

theorem a66362 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66362 ⟨trivial, a66361, trivial⟩

theorem a66363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1659.g66363 ⟨trivial, a66362, trivial, trivial, trivial, trivial⟩

theorem a66364 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1659.g66364 ⟨a66363, a66360, trivial⟩

theorem a66365 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1659.g66365 ⟨trivial, trivial, trivial, trivial⟩

theorem a66366 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1659.g66366 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66367 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66367 ⟨trivial, a66366, trivial⟩

theorem a66368 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1659.g66368 ⟨trivial, a66367, trivial, trivial, trivial⟩

theorem a66369 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66369 ⟨trivial, a66368, trivial⟩

theorem a66370 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66370 ⟨trivial, a66369, trivial⟩

theorem a66371 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1659.g66371 ⟨trivial, trivial, trivial, trivial⟩

theorem a66372 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66372 ⟨trivial, a66371, trivial⟩

theorem a66373 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1659.g66373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1659.g66374 ⟨a66373, a66372, a66370, trivial, trivial, trivial, a66365, trivial⟩

theorem a66375 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1659.g66375 ⟨a66374, trivial, trivial⟩

theorem a66376 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1659.g66376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1659.g66377 ⟨a66376, a66375, trivial⟩

theorem a66378 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66378 ⟨trivial, a66377, trivial⟩

theorem a66379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1659.g66379 ⟨trivial, trivial, trivial, trivial⟩

theorem a66380 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1659.g66380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1659.g66381 ⟨a66380, trivial, trivial, trivial⟩

theorem a66382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66382 ⟨trivial, a66381, trivial⟩

theorem a66383 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1659.g66383 ⟨trivial, a66382, trivial, trivial⟩

theorem a66384 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1659.g66384 ⟨trivial, trivial, trivial, trivial⟩

theorem a66385 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66385 ⟨trivial, a66384, trivial⟩

theorem a66386 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1659.g66386 ⟨trivial, a66385, a66383, trivial⟩

theorem a66387 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66387 ⟨trivial, a66386, trivial⟩

theorem a66388 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1659.g66388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66389 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1659.g66389 ⟨a66388, a66387, trivial, trivial, trivial, a66379, trivial⟩

theorem a66390 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1659.g66390 ⟨a66389, a66378, a66364, trivial⟩

theorem a66391 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1659.g66391 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1659.g66392 ⟨a66391, trivial, trivial, trivial⟩

theorem a66393 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1659.g66393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66394 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1659.g66394 ⟨a66393, trivial, trivial, trivial⟩

theorem a66395 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66395 ⟨trivial, a66394, trivial⟩

theorem a66396 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66396 ⟨trivial, a66395, trivial⟩

theorem a66397 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1659.g66397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1659.g66398 ⟨a66397, a66396, trivial, trivial⟩

theorem a66399 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1659.g66399 ⟨trivial, a66398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
