module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1708
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1709
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1710
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1711
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0426

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68320 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68320 ⟨trivial, a68319, trivial⟩

theorem a68321 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1708.g68321 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68322 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1708.g68322 ⟨a68321, a68320, trivial, trivial, a68318, trivial⟩

theorem a68323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1708.g68323 ⟨a68322, a68317, trivial, trivial⟩

theorem a68324 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1708.g68324 ⟨trivial, trivial, trivial⟩

theorem a68325 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68325 ⟨trivial, a68324, trivial⟩

theorem a68326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1708.g68326 ⟨trivial, a68325, trivial, trivial, trivial⟩

theorem a68327 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1708.g68327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68328 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1708.g68328 ⟨a68327, trivial, trivial, trivial, a68326, trivial⟩

theorem a68329 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1708.g68329 ⟨a68328, a68323, trivial⟩

theorem a68330 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1708.g68330 ⟨a68329, trivial⟩

theorem a68331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1708.g68331 ⟨trivial, trivial, trivial⟩

theorem a68332 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68332 ⟨trivial, a68331, trivial⟩

theorem a68333 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1708.g68333 ⟨trivial, trivial, trivial⟩

theorem a68334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1708.g68334 ⟨trivial, trivial, trivial, trivial, a68333, trivial⟩

theorem a68335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1708.g68335 ⟨a68334, a68332, trivial, trivial⟩

theorem a68336 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1708.g68336 ⟨trivial, trivial, trivial⟩

theorem a68337 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68337 ⟨trivial, a68336, trivial⟩

theorem a68338 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1708.g68338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1708.g68339 ⟨a68338, a68337, trivial, trivial, trivial⟩

theorem a68340 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1708.g68340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68341 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68341 ⟨trivial, a68340, trivial⟩

theorem a68342 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1708.g68342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68343 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1708.g68343 ⟨a68342, a68341, trivial, trivial, a68339, trivial⟩

theorem a68344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1708.g68344 ⟨a68343, a68335, trivial⟩

theorem a68345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1708.g68345 ⟨a68344, trivial⟩

theorem a68346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1708.g68346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68347 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68347 ⟨trivial, a68346, trivial⟩

theorem a68348 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68348 ⟨trivial, a68347, trivial⟩

theorem a68349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68349 ⟨trivial, a68348, trivial⟩

theorem a68350 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68350 ⟨trivial, a68349, trivial⟩

theorem a68351 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1708.g68351 ⟨trivial, a68350, trivial, trivial⟩

theorem a68352 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68352 ⟨trivial, a68351, trivial⟩

theorem a68353 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1708.g68353 ⟨a68352, trivial⟩

theorem a68354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1708.g68354 ⟨a68353, a68345, a68330, trivial⟩

theorem a68355 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1708.g68355 ⟨trivial, trivial, trivial, trivial⟩

theorem a68356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1708.g68356 ⟨trivial, a68355, trivial⟩

theorem a68357 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1708.g68357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68358 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1708.g68358 ⟨a68357, a68356, trivial, trivial⟩

theorem a68359 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1708.g68359 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68360 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1709.g68360 ⟨a68359, a68358, trivial⟩

theorem a68361 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1709.g68361 ⟨a68360, trivial⟩

theorem a68362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1709.g68362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68363 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68363 ⟨trivial, a68362, trivial⟩

theorem a68364 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68364 ⟨trivial, a68363, trivial⟩

theorem a68365 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68365 ⟨trivial, a68364, trivial⟩

theorem a68366 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1709.g68366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1709.g68367 ⟨a68366, a68365, trivial, trivial, trivial, trivial⟩

theorem a68368 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1709.g68368 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68369 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1709.g68369 ⟨a68368, trivial, trivial, trivial, trivial, trivial⟩

theorem a68370 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1709.g68370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68371 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68371 ⟨trivial, a68370, trivial⟩

theorem a68372 : GoodAt (mkPar 12 5) tab12 [6, 0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1709.g68372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68373 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1709.g68373 ⟨a68372, a68371, trivial, trivial, trivial, trivial, a68369, trivial⟩

theorem a68374 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1709.g68374 ⟨trivial, trivial, trivial⟩

theorem a68375 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1709.g68375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68376 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1709.g68376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a68375, trivial⟩

theorem a68377 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1709.g68377 ⟨a68376, a68374, trivial, a68373, trivial⟩

theorem a68378 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68378 ⟨trivial, a68377, trivial⟩

theorem a68379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1709.g68379 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68380 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1709.g68380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a68379, trivial⟩

theorem a68381 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1709.g68381 ⟨trivial, trivial, trivial, a68380, trivial⟩

theorem a68382 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1709.g68382 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68383 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1709.g68383 ⟨trivial, trivial, trivial, trivial, a68382, trivial⟩

theorem a68384 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68384 ⟨trivial, a68383, trivial⟩

theorem a68385 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1709.g68385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68386 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1709.g68386 ⟨a68385, a68384, trivial, trivial, trivial, trivial, trivial, a68381, trivial⟩

theorem a68387 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block1709.g68387 ⟨a68386, a68378, trivial, a68367, trivial, trivial⟩

theorem a68388 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1709.g68388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68389 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1709.g68389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68390 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1709.g68390 ⟨trivial, trivial, trivial, a68389, trivial⟩

theorem a68391 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68391 ⟨trivial, a68390, trivial⟩

theorem a68392 : GoodAt (mkPar 12 5) tab12 [5, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1709.g68392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68393 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 13 Block1709.g68393 ⟨a68392, a68391, trivial, trivial, a68388, trivial, trivial⟩

theorem a68394 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1709.g68394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68395 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1709.g68395 ⟨trivial, trivial, trivial, trivial, a68394, trivial⟩

theorem a68396 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68396 ⟨trivial, a68395, trivial⟩

theorem a68397 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1709.g68397 ⟨trivial, a68396, trivial, trivial, trivial, trivial, trivial⟩

theorem a68398 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1709.g68398 ⟨trivial, a68397, trivial⟩

theorem a68399 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1709.g68399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68400 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1710.g68400 ⟨a68399, a68398, trivial, trivial, trivial, trivial, a68393, trivial⟩

theorem a68401 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1710.g68401 ⟨a68400, trivial, a68387, trivial⟩

theorem a68402 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1710.g68402 ⟨a68401, trivial⟩

theorem a68403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1710.g68403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1710.g68404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68405 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1710.g68405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a68404, trivial⟩

theorem a68406 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1710.g68406 ⟨trivial, trivial, trivial, a68405, trivial⟩

theorem a68407 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1710.g68407 ⟨trivial, a68406, trivial⟩

theorem a68408 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1710.g68408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68409 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block1710.g68409 ⟨a68408, a68407, trivial, a68403, trivial, trivial⟩

theorem a68410 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1710.g68410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68411 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1710.g68411 ⟨a68410, trivial, a68409, trivial⟩

theorem a68412 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1710.g68412 ⟨a68411, trivial⟩

theorem a68413 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1710.g68413 ⟨a68412, a68402, a68361, trivial, trivial⟩

theorem a68414 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1710.g68414 ⟨a68413, a68354, trivial⟩

theorem a68415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1710.g68415 ⟨a68414, trivial⟩

theorem a68416 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1710.g68416 ⟨trivial, trivial, trivial, trivial⟩

theorem a68417 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1710.g68417 ⟨trivial, a68416, trivial⟩

theorem a68418 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1710.g68418 ⟨trivial, a68417, trivial, trivial, trivial, trivial⟩

theorem a68419 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1710.g68419 ⟨a68418, trivial, trivial⟩

theorem a68420 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1710.g68420 ⟨trivial, trivial, trivial, trivial⟩

theorem a68421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1710.g68421 ⟨trivial, trivial, a68420, trivial⟩

theorem a68422 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1710.g68422 ⟨trivial, a68421, trivial⟩

theorem a68423 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1710.g68423 ⟨trivial, a68422, trivial, trivial, trivial⟩

theorem a68424 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1710.g68424 ⟨a68423, trivial⟩

theorem a68425 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1710.g68425 ⟨trivial, trivial, trivial, trivial⟩

theorem a68426 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1710.g68426 ⟨trivial, trivial, a68425, trivial⟩

theorem a68427 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1710.g68427 ⟨trivial, a68426, trivial⟩

theorem a68428 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1710.g68428 ⟨trivial, a68427, trivial, trivial, trivial⟩

theorem a68429 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1710.g68429 ⟨a68428, trivial⟩

theorem a68430 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1710.g68430 ⟨trivial, a68429, a68424, trivial⟩

theorem a68431 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1710.g68431 ⟨trivial, trivial, trivial, trivial⟩

theorem a68432 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1710.g68432 ⟨trivial, trivial, trivial, trivial⟩

theorem a68433 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1710.g68433 ⟨trivial, a68432, trivial, trivial, trivial, trivial⟩

theorem a68434 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1710.g68434 ⟨trivial, trivial, trivial, a68433, trivial⟩

theorem a68435 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1710.g68435 ⟨trivial, a68434, trivial⟩

theorem a68436 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1710.g68436 ⟨trivial, a68435, trivial, trivial, trivial⟩

theorem a68437 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1710.g68437 ⟨a68436, trivial⟩

theorem a68438 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1710.g68438 ⟨trivial, a68437, trivial, trivial, trivial, a68431, trivial⟩

theorem a68439 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1710.g68439 ⟨a68438, a68430, trivial, a68419, trivial⟩

theorem a68440 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1711.g68440 ⟨a68439, trivial, trivial⟩

theorem a68441 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1711.g68441 ⟨a68440, a68415, trivial⟩

theorem a68442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1711.g68442 ⟨trivial, trivial, trivial, trivial⟩

theorem a68443 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1711.g68443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68444 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1711.g68444 ⟨trivial, trivial, a68443, trivial⟩

theorem a68445 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68445 ⟨trivial, a68444, trivial⟩

theorem a68446 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1711.g68446 ⟨trivial, a68445, trivial, trivial, trivial, trivial⟩

theorem a68447 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1711.g68447 ⟨trivial, trivial, a68446, trivial⟩

theorem a68448 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68448 ⟨trivial, a68447, trivial⟩

theorem a68449 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1711.g68449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68450 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 63 Block1711.g68450 ⟨a68449, a68448, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68451 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1711.g68451 ⟨a68450, trivial, trivial, trivial, a68442, trivial⟩

theorem a68452 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1711.g68452 ⟨a68451, trivial, trivial⟩

theorem a68453 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1711.g68453 ⟨trivial, trivial, trivial, trivial⟩

theorem a68454 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1711.g68454 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68455 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1711.g68455 ⟨a68454, trivial, trivial⟩

theorem a68456 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68456 ⟨trivial, a68455, trivial⟩

theorem a68457 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1711.g68457 ⟨trivial, a68456, trivial, trivial, a68453, trivial⟩

theorem a68458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1711.g68458 ⟨a68457, a68452, trivial⟩

theorem a68459 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1711.g68459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68460 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1711.g68460 ⟨a68459, trivial, trivial⟩

theorem a68461 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1711.g68461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68462 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1711.g68462 ⟨a68461, trivial, a68460, trivial⟩

theorem a68463 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1711.g68463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1711.g68464 ⟨a68463, trivial, trivial⟩

theorem a68465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68465 ⟨trivial, a68464, trivial⟩

theorem a68466 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1711.g68466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68467 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1711.g68467 ⟨a68466, a68465, trivial, trivial⟩

theorem a68468 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68468 ⟨trivial, a68467, trivial⟩

theorem a68469 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68469 ⟨trivial, a68468, trivial⟩

theorem a68470 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1711.g68470 ⟨trivial, a68469, trivial, trivial, trivial⟩

theorem a68471 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1711.g68471 ⟨trivial, trivial, trivial, trivial⟩

theorem a68472 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1711.g68472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68473 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1711.g68473 ⟨trivial, trivial, a68472, trivial⟩

theorem a68474 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1711.g68474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a68473, trivial⟩

theorem a68475 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1711.g68475 ⟨a68474, trivial, a68471, trivial, trivial⟩

theorem a68476 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1711.g68476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68477 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1711.g68477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a68476, trivial⟩

theorem a68478 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1711.g68478 ⟨a68477, trivial, a68475, trivial⟩

theorem a68479 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1711.g68479 ⟨trivial, a68478, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
