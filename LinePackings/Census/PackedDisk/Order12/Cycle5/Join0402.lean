module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1608
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1609
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1610
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1611
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0401

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1608.g64320 ⟨a64319, a64318, a64298, trivial⟩

theorem a64321 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1608.g64321 ⟨trivial, trivial, trivial, trivial⟩

theorem a64322 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1608.g64322 ⟨trivial, trivial, a64321, trivial⟩

theorem a64323 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64323 ⟨trivial, a64322, trivial⟩

theorem a64324 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1608.g64324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64325 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1608.g64325 ⟨a64324, a64323, trivial⟩

theorem a64326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1608.g64326 ⟨trivial, trivial, trivial, trivial⟩

theorem a64327 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1608.g64327 ⟨trivial, trivial, trivial, trivial, trivial, a64326, trivial⟩

theorem a64328 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1608.g64328 ⟨a64327, a64325, trivial⟩

theorem a64329 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1608.g64329 ⟨trivial, trivial, trivial⟩

theorem a64330 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1608.g64330 ⟨trivial, trivial, a64329, trivial⟩

theorem a64331 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1608.g64331 ⟨trivial, trivial, a64330, trivial⟩

theorem a64332 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1608.g64332 ⟨trivial, trivial, trivial⟩

theorem a64333 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1608.g64333 ⟨trivial, trivial, a64332, trivial⟩

theorem a64334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1608.g64334 ⟨trivial, trivial, trivial⟩

theorem a64335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1608.g64335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64336 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1608.g64336 ⟨a64335, a64334, trivial⟩

theorem a64337 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1608.g64337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64338 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1608.g64338 ⟨a64337, trivial, trivial⟩

theorem a64339 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64339 ⟨trivial, a64338, trivial⟩

theorem a64340 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1608.g64340 ⟨trivial, trivial, trivial, trivial⟩

theorem a64341 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64341 ⟨trivial, a64340, trivial⟩

theorem a64342 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1608.g64342 ⟨trivial, a64341, trivial, trivial, trivial, trivial, trivial⟩

theorem a64343 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1608.g64343 ⟨a64342, a64339, a64336, trivial⟩

theorem a64344 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64344 ⟨trivial, a64343, trivial⟩

theorem a64345 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1608.g64345 ⟨trivial, a64344, a64333, trivial⟩

theorem a64346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1608.g64346 ⟨trivial, trivial, trivial⟩

theorem a64347 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1608.g64347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64348 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1608.g64348 ⟨a64347, a64346, trivial⟩

theorem a64349 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1608.g64349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64350 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1608.g64350 ⟨a64349, a64348, trivial⟩

theorem a64351 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64351 ⟨trivial, a64350, trivial⟩

theorem a64352 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1608.g64352 ⟨trivial, trivial, trivial⟩

theorem a64353 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1608.g64353 ⟨trivial, trivial, a64352, trivial⟩

theorem a64354 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1608.g64354 ⟨trivial, trivial, trivial, trivial⟩

theorem a64355 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1608.g64355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64356 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64356 ⟨trivial, a64355, trivial⟩

theorem a64357 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1608.g64357 ⟨trivial, a64356, trivial, trivial⟩

theorem a64358 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1608.g64358 ⟨trivial, trivial, trivial, trivial⟩

theorem a64359 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1608.g64359 ⟨trivial, a64358, trivial⟩

theorem a64360 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1609.g64360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64361 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1609.g64361 ⟨a64360, a64359, a64357, a64354, trivial, trivial, trivial, a64353, trivial⟩

theorem a64362 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1609.g64362 ⟨a64361, a64351, a64345, a64331, trivial, trivial, a64328, trivial⟩

theorem a64363 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1609.g64363 ⟨a64362, a64320, trivial, trivial⟩

theorem a64364 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1609.g64364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64365 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1609.g64365 ⟨a64364, trivial, trivial, trivial, trivial⟩

theorem a64366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1609.g64366 ⟨a64365, trivial, trivial⟩

theorem a64367 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1609.g64367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1609.g64368 ⟨a64367, trivial, trivial⟩

theorem a64369 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1609.g64369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64370 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1609.g64370 ⟨a64369, trivial, trivial, trivial, a64368, trivial⟩

theorem a64371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1609.g64371 ⟨a64370, a64366, trivial⟩

theorem a64372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1609.g64372 ⟨trivial, trivial, trivial, trivial⟩

theorem a64373 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1609.g64373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64374 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1609.g64374 ⟨a64373, trivial, trivial, trivial, a64372, trivial⟩

theorem a64375 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1609.g64375 ⟨a64374, a64371, trivial⟩

theorem a64376 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1609.g64376 ⟨trivial, a64375, trivial⟩

theorem a64377 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1609.g64377 ⟨trivial, a64376, trivial⟩

theorem a64378 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1609.g64378 ⟨trivial, trivial, trivial, trivial⟩

theorem a64379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1609.g64379 ⟨trivial, trivial, trivial⟩

theorem a64380 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1609.g64380 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64381 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1609.g64381 ⟨a64380, trivial, a64379, trivial⟩

theorem a64382 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1609.g64382 ⟨trivial, a64381, trivial⟩

theorem a64383 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1609.g64383 ⟨trivial, a64382, trivial⟩

theorem a64384 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1609.g64384 ⟨trivial, trivial, trivial⟩

theorem a64385 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1609.g64385 ⟨trivial, a64384, trivial⟩

theorem a64386 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1609.g64386 ⟨a64385, trivial⟩

theorem a64387 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1609.g64387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64388 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1609.g64388 ⟨a64387, a64386, a64383, trivial, trivial, trivial, a64378, trivial⟩

theorem a64389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1609.g64389 ⟨a64388, a64377, trivial, trivial⟩

theorem a64390 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1609.g64390 ⟨trivial, trivial, trivial⟩

theorem a64391 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1609.g64391 ⟨a64390, a64389, trivial⟩

theorem a64392 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1609.g64392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64393 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1609.g64393 ⟨trivial, trivial, trivial, a64392, trivial⟩

theorem a64394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1609.g64394 ⟨trivial, trivial, trivial⟩

theorem a64395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1609.g64395 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64396 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1609.g64396 ⟨a64395, a64394, trivial⟩

theorem a64397 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1609.g64397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64398 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1609.g64398 ⟨a64397, a64396, trivial⟩

theorem a64399 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1609.g64399 ⟨trivial, a64398, trivial⟩

theorem a64400 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1610.g64400 ⟨trivial, trivial, trivial, trivial⟩

theorem a64401 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64401 ⟨trivial, a64400, trivial⟩

theorem a64402 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1610.g64402 ⟨trivial, a64401, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64403 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1610.g64403 ⟨a64402, a64399, a64393, trivial, trivial⟩

theorem a64404 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1610.g64404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64405 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1610.g64405 ⟨trivial, trivial, trivial⟩

theorem a64406 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1610.g64406 ⟨trivial, trivial, a64405, trivial⟩

theorem a64407 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64407 ⟨trivial, a64406, trivial⟩

theorem a64408 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1610.g64408 ⟨trivial, a64407, trivial, trivial, trivial⟩

theorem a64409 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64409 ⟨trivial, a64408, trivial⟩

theorem a64410 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1610.g64410 ⟨trivial, a64409, a64404, trivial⟩

theorem a64411 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1610.g64411 ⟨trivial, trivial, trivial, trivial⟩

theorem a64412 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1610.g64412 ⟨trivial, trivial, trivial⟩

theorem a64413 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1610.g64413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64414 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1610.g64414 ⟨a64413, a64412, trivial⟩

theorem a64415 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64415 ⟨trivial, a64414, trivial⟩

theorem a64416 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1610.g64416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64417 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1610.g64417 ⟨a64416, a64415, a64411, trivial, trivial⟩

theorem a64418 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64418 ⟨trivial, a64417, trivial⟩

theorem a64419 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1610.g64419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64420 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1610.g64420 ⟨trivial, trivial, trivial, trivial⟩

theorem a64421 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 222 Block1610.g64421 ⟨trivial, trivial, a64420, trivial, trivial, trivial, trivial, a64419, trivial⟩

theorem a64422 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1610.g64422 ⟨a64421, a64418, a64410, trivial, trivial, a64403, trivial⟩

theorem a64423 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1610.g64423 ⟨a64422, a64391, a64363, trivial⟩

theorem a64424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1610.g64424 ⟨trivial, trivial, trivial, trivial⟩

theorem a64425 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1610.g64425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64426 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1610.g64426 ⟨a64425, a64424, trivial, trivial⟩

theorem a64427 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1610.g64427 ⟨trivial, trivial, a64426, trivial⟩

theorem a64428 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64428 ⟨trivial, a64427, trivial⟩

theorem a64429 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1610.g64429 ⟨a64428, a64423, trivial⟩

theorem a64430 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1610.g64430 ⟨trivial, trivial, trivial⟩

theorem a64431 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64431 ⟨trivial, a64430, trivial⟩

theorem a64432 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1610.g64432 ⟨trivial, a64431, trivial, trivial, trivial⟩

theorem a64433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 13 Block1610.g64433 ⟨trivial, trivial, a64432, trivial, trivial⟩

theorem a64434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1610.g64434 ⟨trivial, trivial, trivial, trivial⟩

theorem a64435 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64435 ⟨trivial, a64434, trivial⟩

theorem a64436 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64436 ⟨trivial, a64435, trivial⟩

theorem a64437 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1610.g64437 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1610.g64438 ⟨trivial, trivial, trivial, trivial⟩

theorem a64439 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1610.g64439 ⟨trivial, a64438, trivial⟩

theorem a64440 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64440 ⟨trivial, a64439, trivial⟩

theorem a64441 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64441 ⟨trivial, a64440, trivial⟩

theorem a64442 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1611.g64442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64443 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1611.g64443 ⟨a64442, a64441, trivial, a64437, trivial, trivial, trivial, a64436, trivial⟩

theorem a64444 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1611.g64444 ⟨a64443, a64433, trivial, trivial⟩

theorem a64445 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1611.g64445 ⟨trivial, trivial, trivial, trivial⟩

theorem a64446 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1611.g64446 ⟨trivial, trivial, trivial⟩

theorem a64447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64447 ⟨trivial, a64446, trivial⟩

theorem a64448 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64448 ⟨trivial, a64447, trivial⟩

theorem a64449 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1611.g64449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64450 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1611.g64450 ⟨a64449, a64448, trivial, trivial⟩

theorem a64451 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64451 ⟨trivial, a64450, trivial⟩

theorem a64452 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1611.g64452 ⟨trivial, a64451, trivial, a64445, trivial⟩

theorem a64453 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1611.g64453 ⟨trivial, trivial, trivial⟩

theorem a64454 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64454 ⟨trivial, a64453, trivial⟩

theorem a64455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1611.g64455 ⟨trivial, a64454, trivial, trivial, trivial⟩

theorem a64456 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1611.g64456 ⟨trivial, trivial, a64455, trivial⟩

theorem a64457 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1611.g64457 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64458 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 239 Block1611.g64458 ⟨trivial, trivial, trivial, a64457, trivial, trivial, trivial, trivial, trivial⟩

theorem a64459 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1611.g64459 ⟨a64458, a64456, trivial, trivial⟩

theorem a64460 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64460 ⟨trivial, a64459, trivial⟩

theorem a64461 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1611.g64461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64462 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1611.g64462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64463 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64463 ⟨trivial, a64462, trivial⟩

theorem a64464 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1611.g64464 ⟨trivial, a64463, trivial, trivial, trivial, trivial, trivial, a64461, trivial⟩

theorem a64465 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1611.g64465 ⟨a64464, a64460, a64452, a64444, trivial⟩

theorem a64466 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1611.g64466 ⟨trivial, trivial, trivial⟩

theorem a64467 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1611.g64467 ⟨trivial, trivial, trivial⟩

theorem a64468 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1611.g64468 ⟨trivial, trivial, a64467, trivial⟩

theorem a64469 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1611.g64469 ⟨trivial, trivial, trivial⟩

theorem a64470 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64470 ⟨trivial, a64469, trivial⟩

theorem a64471 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 8 Block1611.g64471 ⟨trivial, a64470, a64468, a64466, trivial⟩

theorem a64472 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1611.g64472 ⟨trivial, trivial, trivial⟩

theorem a64473 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1611.g64473 ⟨trivial, a64472, trivial⟩

theorem a64474 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1611.g64474 ⟨trivial, a64473, trivial, trivial⟩

theorem a64475 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1611.g64475 ⟨trivial, trivial, a64474, trivial⟩

theorem a64476 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1611.g64476 ⟨trivial, trivial, a64475, trivial⟩

theorem a64477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1611.g64477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1611.g64478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64479 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1611.g64479 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
