module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1532
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1533
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1534
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1535
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0382

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a61280 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1532.g61280 ⟨trivial, trivial, trivial⟩

theorem a61281 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61281 ⟨trivial, a61280, trivial⟩

theorem a61282 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1532.g61282 ⟨trivial, a61281, a61279, trivial⟩

theorem a61283 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1532.g61283 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61284 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1532.g61284 ⟨trivial, trivial, trivial, trivial⟩

theorem a61285 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 222 Block1532.g61285 ⟨trivial, trivial, a61284, trivial, trivial, trivial, trivial, a61283, trivial⟩

theorem a61286 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1532.g61286 ⟨a61285, trivial, a61282, trivial, trivial, a61278, trivial⟩

theorem a61287 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1532.g61287 ⟨a61286, trivial, a61275, trivial⟩

theorem a61288 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61288 ⟨trivial, a61287, trivial⟩

theorem a61289 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1532.g61289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61290 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1532.g61290 ⟨a61289, trivial, trivial, trivial, trivial⟩

theorem a61291 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1532.g61291 ⟨trivial, trivial, trivial, trivial⟩

theorem a61292 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1532.g61292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61293 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1532.g61293 ⟨a61292, trivial, trivial, a61291, trivial⟩

theorem a61294 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61294 ⟨trivial, a61293, trivial⟩

theorem a61295 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1532.g61295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61296 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1532.g61296 ⟨a61295, a61294, trivial, trivial, trivial, trivial, a61290, trivial⟩

theorem a61297 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1532.g61297 ⟨a61296, a61288, a61267, trivial, trivial⟩

theorem a61298 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1532.g61298 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61299 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61299 ⟨trivial, a61298, trivial⟩

theorem a61300 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1532.g61300 ⟨a61299, a61297, trivial⟩

theorem a61301 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1532.g61301 ⟨trivial, trivial, trivial⟩

theorem a61302 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1532.g61302 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1532.g61303 ⟨a61302, trivial, a61301, trivial⟩

theorem a61304 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61304 ⟨trivial, a61303, trivial⟩

theorem a61305 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1532.g61305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61306 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1532.g61306 ⟨a61305, a61304, trivial, trivial, trivial⟩

theorem a61307 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1532.g61307 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61308 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1532.g61308 ⟨a61307, trivial, trivial⟩

theorem a61309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1532.g61309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61310 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1532.g61310 ⟨a61309, a61308, trivial⟩

theorem a61311 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1532.g61311 ⟨trivial, trivial, trivial, trivial⟩

theorem a61312 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1532.g61312 ⟨trivial, trivial, a61311, trivial, trivial, trivial, trivial, trivial⟩

theorem a61313 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1532.g61313 ⟨a61312, trivial, trivial, a61310, trivial⟩

theorem a61314 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61314 ⟨trivial, a61313, trivial⟩

theorem a61315 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1532.g61315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61316 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1532.g61316 ⟨a61315, a61314, trivial, trivial, trivial, trivial⟩

theorem a61317 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1532.g61317 ⟨trivial, a61316, trivial⟩

theorem a61318 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1532.g61318 ⟨trivial, trivial, trivial, trivial⟩

theorem a61319 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1532.g61319 ⟨trivial, trivial, trivial, trivial, a61318, trivial⟩

theorem a61320 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1533.g61320 ⟨trivial, a61319, trivial⟩

theorem a61321 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1533.g61321 ⟨trivial, a61320, trivial, trivial, trivial, trivial, trivial⟩

theorem a61322 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1533.g61322 ⟨a61321, trivial⟩

theorem a61323 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1533.g61323 ⟨trivial, a61322, trivial, trivial, trivial, trivial, trivial⟩

theorem a61324 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1533.g61324 ⟨a61323, a61317, trivial, trivial, trivial, a61306, trivial⟩

theorem a61325 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1533.g61325 ⟨a61324, a61300, trivial, trivial, a61266, trivial⟩

theorem a61326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1533.g61326 ⟨a61325, trivial, trivial, a61246, trivial⟩

theorem a61327 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1533.g61327 ⟨a61326, a61198, trivial⟩

theorem a61328 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1533.g61328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61329 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1533.g61329 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1533.g61330 ⟨a61329, a61328, trivial⟩

theorem a61331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1533.g61331 ⟨a61330, trivial⟩

theorem a61332 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1533.g61332 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61333 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1533.g61333 ⟨trivial, a61332, trivial⟩

theorem a61334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1533.g61334 ⟨a61333, trivial⟩

theorem a61335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1533.g61335 ⟨a61334, a61331, trivial, trivial⟩

theorem a61336 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1533.g61336 ⟨trivial, trivial, trivial, trivial⟩

theorem a61337 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1533.g61337 ⟨trivial, a61336, trivial⟩

theorem a61338 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1533.g61338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61339 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1533.g61339 ⟨a61338, a61337, trivial, trivial, trivial, trivial⟩

theorem a61340 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1533.g61340 ⟨a61339, trivial⟩

theorem a61341 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1533.g61341 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61342 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1533.g61342 ⟨a61341, trivial⟩

theorem a61343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1533.g61343 ⟨a61342, a61340, trivial, trivial, trivial⟩

theorem a61344 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1533.g61344 ⟨a61343, a61335, trivial⟩

theorem a61345 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1533.g61345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61346 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1533.g61346 ⟨trivial, a61345, trivial⟩

theorem a61347 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1533.g61347 ⟨trivial, a61346, trivial, trivial, trivial⟩

theorem a61348 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1533.g61348 ⟨a61347, trivial⟩

theorem a61349 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1533.g61349 ⟨trivial, a61348, trivial, trivial, trivial, trivial⟩

theorem a61350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1533.g61350 ⟨a61349, trivial, trivial, trivial⟩

theorem a61351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1533.g61351 ⟨a61350, a61344, trivial⟩

theorem a61352 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1533.g61352 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61353 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1533.g61353 ⟨a61352, trivial, trivial, trivial⟩

theorem a61354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1533.g61354 ⟨a61353, a61351, trivial⟩

theorem a61355 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1533.g61355 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1533.g61356 ⟨a61355, trivial, trivial, trivial, trivial⟩

theorem a61357 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1533.g61357 ⟨a61356, a61354, trivial⟩

theorem a61358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1533.g61358 ⟨trivial, trivial, trivial, trivial⟩

theorem a61359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1533.g61359 ⟨trivial, a61358, trivial⟩

theorem a61360 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61360 ⟨trivial, a61359, trivial⟩

theorem a61361 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61361 ⟨trivial, a61360, trivial⟩

theorem a61362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1534.g61362 ⟨trivial, trivial, a61361, trivial⟩

theorem a61363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1534.g61363 ⟨trivial, trivial, trivial⟩

theorem a61364 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61364 ⟨trivial, a61363, trivial⟩

theorem a61365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61365 ⟨trivial, a61364, trivial⟩

theorem a61366 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61366 ⟨trivial, a61365, trivial⟩

theorem a61367 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1534.g61367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61368 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1534.g61368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61367, trivial⟩

theorem a61369 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1534.g61369 ⟨a61368, a61366, trivial, trivial, a61362, trivial⟩

theorem a61370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1534.g61370 ⟨a61369, a61357, trivial⟩

theorem a61371 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1534.g61371 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61372 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1534.g61372 ⟨a61371, trivial, trivial⟩

theorem a61373 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1534.g61373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61374 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1534.g61374 ⟨a61373, a61372, trivial⟩

theorem a61375 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1534.g61375 ⟨trivial, trivial, trivial, trivial⟩

theorem a61376 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1534.g61376 ⟨trivial, trivial, trivial⟩

theorem a61377 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61377 ⟨trivial, a61376, trivial⟩

theorem a61378 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1534.g61378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61379 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1534.g61379 ⟨a61378, a61377, trivial, trivial, a61375, trivial⟩

theorem a61380 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1534.g61380 ⟨a61379, a61374, trivial⟩

theorem a61381 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61381 ⟨trivial, a61380, trivial⟩

theorem a61382 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1534.g61382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61383 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1534.g61383 ⟨a61382, a61381, trivial, trivial⟩

theorem a61384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1534.g61384 ⟨trivial, trivial, trivial⟩

theorem a61385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1534.g61385 ⟨a61384, trivial⟩

theorem a61386 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1534.g61386 ⟨a61385, trivial, trivial, trivial⟩

theorem a61387 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1534.g61387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61388 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1534.g61388 ⟨a61387, trivial⟩

theorem a61389 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1534.g61389 ⟨trivial, a61388, trivial, trivial, trivial⟩

theorem a61390 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1534.g61390 ⟨a61389, a61386, trivial⟩

theorem a61391 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1534.g61391 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61392 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1534.g61392 ⟨a61391, trivial⟩

theorem a61393 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1534.g61393 ⟨trivial, a61392, trivial, trivial, trivial, trivial⟩

theorem a61394 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1534.g61394 ⟨a61393, trivial, trivial, trivial⟩

theorem a61395 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1534.g61395 ⟨a61394, a61390, trivial⟩

theorem a61396 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1534.g61396 ⟨trivial, trivial, trivial⟩

theorem a61397 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1534.g61397 ⟨trivial, trivial, trivial⟩

theorem a61398 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1534.g61398 ⟨trivial, a61397, trivial, trivial⟩

theorem a61399 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1534.g61399 ⟨trivial, a61398, trivial⟩

theorem a61400 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1535.g61400 ⟨trivial, a61399, trivial, trivial, trivial, a61396, trivial⟩

theorem a61401 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1535.g61401 ⟨a61400, trivial, trivial, trivial⟩

theorem a61402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61402 ⟨a61401, a61395, trivial⟩

theorem a61403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1535.g61403 ⟨trivial, trivial, trivial⟩

theorem a61404 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1535.g61404 ⟨trivial, trivial, trivial, trivial⟩

theorem a61405 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61405 ⟨trivial, a61404, trivial⟩

theorem a61406 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1535.g61406 ⟨trivial, a61405, trivial, trivial, trivial, trivial, trivial⟩

theorem a61407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1535.g61407 ⟨a61406, trivial, trivial, a61403, trivial⟩

theorem a61408 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61408 ⟨a61407, a61402, trivial⟩

theorem a61409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1535.g61409 ⟨trivial, trivial, trivial⟩

theorem a61410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61410 ⟨trivial, a61409, trivial⟩

theorem a61411 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1535.g61411 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61412 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61412 ⟨a61411, a61410, trivial⟩

theorem a61413 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1535.g61413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1535.g61414 ⟨a61413, trivial, a61412, trivial⟩

theorem a61415 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1535.g61415 ⟨trivial, trivial, trivial⟩

theorem a61416 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1535.g61416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61417 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61417 ⟨a61416, a61415, trivial⟩

theorem a61418 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61418 ⟨trivial, a61417, trivial⟩

theorem a61419 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1535.g61419 ⟨trivial, trivial, trivial, trivial⟩

theorem a61420 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1535.g61420 ⟨trivial, trivial, trivial, a61419, trivial⟩

theorem a61421 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1535.g61421 ⟨trivial, trivial, trivial, trivial⟩

theorem a61422 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61422 ⟨trivial, a61421, trivial⟩

theorem a61423 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1535.g61423 ⟨trivial, a61422, trivial, trivial, trivial, trivial, trivial, a61420, trivial⟩

theorem a61424 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1535.g61424 ⟨a61423, a61418, trivial, trivial, a61414, trivial⟩

theorem a61425 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61425 ⟨a61424, a61408, trivial⟩

theorem a61426 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1535.g61426 ⟨trivial, trivial, trivial⟩

theorem a61427 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61427 ⟨trivial, a61426, trivial⟩

theorem a61428 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61428 ⟨a61427, a61425, trivial⟩

theorem a61429 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1535.g61429 ⟨trivial, trivial, trivial, trivial⟩

theorem a61430 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1535.g61430 ⟨a61429, trivial⟩

theorem a61431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1535.g61431 ⟨trivial, a61430, trivial, trivial, trivial⟩

theorem a61432 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1535.g61432 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1535.g61433 ⟨a61432, a61431, trivial⟩

theorem a61434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61434 ⟨trivial, a61433, trivial⟩

theorem a61435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61435 ⟨trivial, a61434, trivial⟩

theorem a61436 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61436 ⟨trivial, a61435, trivial⟩

theorem a61437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1535.g61437 ⟨trivial, trivial, trivial⟩

theorem a61438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61438 ⟨trivial, a61437, trivial⟩

theorem a61439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1535.g61439 ⟨trivial, a61438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
