module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1332
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1333
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1334
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1335
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0332

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a53280 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1332.g53280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53281 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1332.g53281 ⟨a53280, trivial, trivial⟩

theorem a53282 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53282 ⟨trivial, a53281, trivial⟩

theorem a53283 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1332.g53283 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1332.g53284 ⟨a53283, a53282, a53279, trivial⟩

theorem a53285 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53285 ⟨trivial, a53284, trivial⟩

theorem a53286 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1332.g53286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53287 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53287 ⟨trivial, a53286, trivial⟩

theorem a53288 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1332.g53288 ⟨trivial, a53287, trivial, trivial, trivial, trivial, trivial⟩

theorem a53289 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1332.g53289 ⟨a53288, a53285, a53278, trivial⟩

theorem a53290 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53290 ⟨trivial, a53289, trivial⟩

theorem a53291 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1332.g53291 ⟨trivial, a53290, a53274, trivial⟩

theorem a53292 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1332.g53292 ⟨trivial, trivial, trivial⟩

theorem a53293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53293 ⟨trivial, trivial, trivial, trivial⟩

theorem a53294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53294 ⟨trivial, a53293, trivial⟩

theorem a53295 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1332.g53295 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1332.g53296 ⟨a53295, a53294, trivial⟩

theorem a53297 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53297 ⟨trivial, a53296, trivial⟩

theorem a53298 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53298 ⟨trivial, trivial, trivial, trivial⟩

theorem a53299 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53299 ⟨trivial, a53298, trivial⟩

theorem a53300 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1332.g53300 ⟨trivial, a53299, trivial, trivial, trivial, trivial, trivial⟩

theorem a53301 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1332.g53301 ⟨a53300, a53297, a53292, trivial⟩

theorem a53302 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53302 ⟨trivial, a53301, trivial⟩

theorem a53303 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53303 ⟨trivial, trivial, trivial, trivial⟩

theorem a53304 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53304 ⟨trivial, a53303, trivial⟩

theorem a53305 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1332.g53305 ⟨trivial, a53304, trivial, trivial, trivial⟩

theorem a53306 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53306 ⟨trivial, trivial, trivial, trivial⟩

theorem a53307 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1332.g53307 ⟨a53306, trivial⟩

theorem a53308 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53308 ⟨trivial, trivial, trivial, trivial⟩

theorem a53309 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1332.g53309 ⟨a53308, trivial⟩

theorem a53310 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1332.g53310 ⟨trivial, a53309, a53307, trivial⟩

theorem a53311 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53311 ⟨trivial, trivial, trivial, trivial⟩

theorem a53312 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53312 ⟨trivial, a53311, trivial⟩

theorem a53313 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1332.g53313 ⟨trivial, a53312, trivial, trivial, trivial⟩

theorem a53314 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53314 ⟨trivial, trivial, trivial, trivial⟩

theorem a53315 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1332.g53315 ⟨trivial, trivial, trivial, trivial⟩

theorem a53316 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53316 ⟨trivial, a53315, trivial⟩

theorem a53317 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1332.g53317 ⟨trivial, a53316, a53314, trivial, trivial⟩

theorem a53318 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1332.g53318 ⟨trivial, a53317, trivial⟩

theorem a53319 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1332.g53319 ⟨trivial, a53318, trivial, a53313, trivial⟩

theorem a53320 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1333.g53320 ⟨a53319, trivial⟩

theorem a53321 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1333.g53321 ⟨trivial, a53320, trivial, trivial⟩

theorem a53322 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1333.g53322 ⟨trivial, trivial, trivial, trivial⟩

theorem a53323 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1333.g53323 ⟨trivial, a53322, trivial⟩

theorem a53324 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1333.g53324 ⟨trivial, a53323, trivial, trivial, trivial⟩

theorem a53325 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1333.g53325 ⟨trivial, a53324, trivial⟩

theorem a53326 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1333.g53326 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53327 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1333.g53327 ⟨a53326, a53325, a53321, a53310, trivial, trivial, a53305, trivial⟩

theorem a53328 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1333.g53328 ⟨a53327, a53302, a53291, trivial, trivial, a53273, trivial⟩

theorem a53329 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1333.g53329 ⟨a53328, a53265, trivial, trivial, a53254, trivial⟩

theorem a53330 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1333.g53330 ⟨a53329, a53230, trivial⟩

theorem a53331 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1333.g53331 ⟨trivial, trivial, trivial, trivial⟩

theorem a53332 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1333.g53332 ⟨trivial, a53331, trivial⟩

theorem a53333 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1333.g53333 ⟨a53332, trivial⟩

theorem a53334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1333.g53334 ⟨a53333, trivial, trivial, trivial⟩

theorem a53335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1333.g53335 ⟨a53334, trivial, trivial⟩

theorem a53336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1333.g53336 ⟨a53335, trivial⟩

theorem a53337 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1333.g53337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53338 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1333.g53338 ⟨a53337, trivial, trivial⟩

theorem a53339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1333.g53339 ⟨trivial, trivial, trivial, trivial⟩

theorem a53340 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1333.g53340 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53341 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1333.g53341 ⟨a53340, trivial, a53339, trivial⟩

theorem a53342 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1333.g53342 ⟨trivial, a53341, trivial⟩

theorem a53343 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1333.g53343 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53344 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1333.g53344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53345 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1333.g53345 ⟨trivial, a53344, trivial⟩

theorem a53346 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1333.g53346 ⟨trivial, a53345, trivial, trivial, trivial, trivial, a53343, trivial⟩

theorem a53347 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1333.g53347 ⟨a53346, a53342, trivial, trivial⟩

theorem a53348 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1333.g53348 ⟨a53347, trivial⟩

theorem a53349 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1333.g53349 ⟨trivial, a53348, trivial⟩

theorem a53350 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1333.g53350 ⟨trivial, trivial, trivial, trivial⟩

theorem a53351 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1333.g53351 ⟨trivial, trivial, trivial, trivial, trivial, a53350, trivial⟩

theorem a53352 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1333.g53352 ⟨a53351, a53349, trivial, trivial, a53338, trivial⟩

theorem a53353 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1333.g53353 ⟨a53352, trivial, trivial⟩

theorem a53354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1333.g53354 ⟨a53353, a53336, trivial⟩

theorem a53355 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1333.g53355 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53356 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1333.g53356 ⟨a53355, trivial, trivial⟩

theorem a53357 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1333.g53357 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53358 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1333.g53358 ⟨a53357, a53356, trivial⟩

theorem a53359 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1333.g53359 ⟨trivial, trivial, trivial, trivial⟩

theorem a53360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1334.g53360 ⟨trivial, trivial, trivial⟩

theorem a53361 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53361 ⟨trivial, a53360, trivial⟩

theorem a53362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1334.g53362 ⟨trivial, a53361, trivial, trivial⟩

theorem a53363 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1334.g53363 ⟨trivial, trivial, trivial⟩

theorem a53364 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53364 ⟨trivial, a53363, trivial⟩

theorem a53365 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1334.g53365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53366 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1334.g53366 ⟨a53365, a53364, trivial, trivial⟩

theorem a53367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53367 ⟨trivial, a53366, trivial⟩

theorem a53368 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1334.g53368 ⟨trivial, a53367, a53362, trivial⟩

theorem a53369 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53369 ⟨trivial, a53368, trivial⟩

theorem a53370 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53370 ⟨trivial, a53369, trivial⟩

theorem a53371 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1334.g53371 ⟨trivial, trivial, trivial⟩

theorem a53372 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1334.g53372 ⟨a53371, trivial⟩

theorem a53373 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1334.g53373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1334.g53374 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1334.g53375 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53376 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53376 ⟨trivial, a53375, trivial⟩

theorem a53377 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1334.g53377 ⟨trivial, a53376, trivial, a53374, trivial⟩

theorem a53378 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1334.g53378 ⟨a53377, trivial⟩

theorem a53379 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53379 ⟨trivial, a53378, trivial⟩

theorem a53380 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1334.g53380 ⟨trivial, trivial, a53379, trivial, trivial, trivial, a53373, trivial⟩

theorem a53381 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1334.g53381 ⟨a53380, a53372, a53370, trivial, trivial, a53359, trivial⟩

theorem a53382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1334.g53382 ⟨a53381, trivial, trivial, a53358, trivial⟩

theorem a53383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1334.g53383 ⟨a53382, a53354, trivial⟩

theorem a53384 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1334.g53384 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53385 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1334.g53385 ⟨a53384, trivial, trivial⟩

theorem a53386 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1334.g53386 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53387 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1334.g53387 ⟨a53386, trivial, trivial⟩

theorem a53388 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1334.g53388 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1334.g53389 ⟨a53388, a53387, trivial⟩

theorem a53390 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53390 ⟨trivial, a53389, trivial⟩

theorem a53391 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1334.g53391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53392 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1334.g53392 ⟨a53391, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1334.g53393 ⟨a53392, a53390, a53385, trivial⟩

theorem a53394 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1334.g53394 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53395 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1334.g53395 ⟨a53394, trivial, trivial⟩

theorem a53396 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1334.g53396 ⟨a53395, trivial⟩

theorem a53397 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1334.g53397 ⟨trivial, trivial, trivial, trivial⟩

theorem a53398 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1334.g53398 ⟨trivial, trivial, trivial, trivial⟩

theorem a53399 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1334.g53399 ⟨trivial, a53398, trivial⟩

theorem a53400 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1335.g53400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53401 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1335.g53401 ⟨a53400, a53399, trivial, a53397, trivial⟩

theorem a53402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1335.g53402 ⟨trivial, trivial, trivial, trivial⟩

theorem a53403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1335.g53403 ⟨trivial, trivial, trivial, trivial⟩

theorem a53404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53404 ⟨trivial, a53403, trivial⟩

theorem a53405 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1335.g53405 ⟨trivial, a53404, a53402, trivial⟩

theorem a53406 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53406 ⟨trivial, a53405, trivial⟩

theorem a53407 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53407 ⟨trivial, a53406, trivial⟩

theorem a53408 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1335.g53408 ⟨trivial, trivial, trivial, trivial⟩

theorem a53409 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1335.g53409 ⟨a53408, trivial⟩

theorem a53410 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1335.g53410 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53411 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1335.g53411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53412 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53412 ⟨trivial, a53411, trivial⟩

theorem a53413 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1335.g53413 ⟨trivial, a53412, trivial, trivial, trivial⟩

theorem a53414 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53414 ⟨trivial, a53413, trivial⟩

theorem a53415 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53415 ⟨trivial, a53414, trivial⟩

theorem a53416 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block1335.g53416 ⟨trivial, trivial, a53415, trivial, trivial, trivial, trivial, a53410, trivial⟩

theorem a53417 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1335.g53417 ⟨a53416, a53409, a53407, trivial, trivial, trivial, a53401, trivial⟩

theorem a53418 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1335.g53418 ⟨a53417, a53396, trivial, trivial, a53393, trivial⟩

theorem a53419 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1335.g53419 ⟨a53418, a53383, trivial⟩

theorem a53420 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1335.g53420 ⟨trivial, trivial, trivial⟩

theorem a53421 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53421 ⟨trivial, a53420, trivial⟩

theorem a53422 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53422 ⟨trivial, a53421, trivial⟩

theorem a53423 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1335.g53423 ⟨a53422, a53419, trivial⟩

theorem a53424 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1335.g53424 ⟨trivial, trivial, trivial, trivial⟩

theorem a53425 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1335.g53425 ⟨a53424, trivial⟩

theorem a53426 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1335.g53426 ⟨trivial, a53425, trivial, trivial, trivial⟩

theorem a53427 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1335.g53427 ⟨trivial, trivial, a53426, trivial, trivial, trivial, trivial⟩

theorem a53428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1335.g53428 ⟨a53427, trivial, trivial⟩

theorem a53429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1335.g53429 ⟨a53428, trivial, trivial⟩

theorem a53430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1335.g53430 ⟨trivial, trivial, trivial⟩

theorem a53431 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1335.g53431 ⟨trivial, trivial, trivial⟩

theorem a53432 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1335.g53432 ⟨trivial, a53431, trivial⟩

theorem a53433 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1335.g53433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53434 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 247 Block1335.g53434 ⟨trivial, trivial, trivial, trivial, a53433, trivial, trivial, trivial, trivial⟩

theorem a53435 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1335.g53435 ⟨a53434, a53432, trivial, trivial, a53430, trivial⟩

theorem a53436 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1335.g53436 ⟨a53435, a53429, trivial⟩

theorem a53437 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1335.g53437 ⟨trivial, trivial, trivial, trivial⟩

theorem a53438 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1335.g53438 ⟨trivial, trivial, a53437, trivial, trivial, trivial, trivial, trivial⟩

theorem a53439 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1335.g53439 ⟨a53438, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
