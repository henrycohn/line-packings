module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2484
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2485
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2486
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2487
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0620

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a99360 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2484.g99360 ⟨a99359, trivial, trivial⟩

theorem a99361 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2484.g99361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2484.g99362 ⟨a99361, a99360, trivial⟩

theorem a99363 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2484.g99363 ⟨trivial, a99362, trivial⟩

theorem a99364 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2484.g99364 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2484.g99365 ⟨a99364, a99363, a99358, trivial⟩

theorem a99366 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2484.g99366 ⟨trivial, trivial, trivial, trivial⟩

theorem a99367 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2484.g99367 ⟨trivial, a99366, trivial⟩

theorem a99368 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2484.g99368 ⟨trivial, trivial, a99367, trivial⟩

theorem a99369 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2484.g99369 ⟨trivial, trivial, a99368, trivial, trivial⟩

theorem a99370 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2484.g99370 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2484.g99371 ⟨a99370, trivial, trivial⟩

theorem a99372 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2484.g99372 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99373 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2484.g99373 ⟨a99372, a99371, trivial⟩

theorem a99374 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2484.g99374 ⟨trivial, trivial, trivial⟩

theorem a99375 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2484.g99375 ⟨trivial, a99374, trivial⟩

theorem a99376 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2484.g99376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99377 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2484.g99377 ⟨a99376, a99375, a99373, trivial⟩

theorem a99378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2484.g99378 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2484.g99379 ⟨a99378, trivial, trivial⟩

theorem a99380 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2484.g99380 ⟨trivial, trivial, trivial⟩

theorem a99381 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2484.g99381 ⟨trivial, a99380, trivial, trivial, trivial, trivial, trivial⟩

theorem a99382 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2484.g99382 ⟨a99381, a99379, trivial⟩

theorem a99383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2484.g99383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99384 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2484.g99384 ⟨a99383, trivial, trivial⟩

theorem a99385 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2484.g99385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99386 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2484.g99386 ⟨a99385, a99384, trivial⟩

theorem a99387 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2484.g99387 ⟨trivial, a99386, trivial⟩

theorem a99388 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2484.g99388 ⟨trivial, trivial, trivial, trivial⟩

theorem a99389 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2484.g99389 ⟨trivial, a99388, trivial⟩

theorem a99390 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2484.g99390 ⟨trivial, a99389, trivial, trivial, trivial, trivial, trivial⟩

theorem a99391 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2484.g99391 ⟨a99390, a99387, a99382, trivial⟩

theorem a99392 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2484.g99392 ⟨trivial, a99391, trivial⟩

theorem a99393 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2484.g99393 ⟨trivial, a99392, a99377, trivial⟩

theorem a99394 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2484.g99394 ⟨trivial, trivial, trivial, trivial⟩

theorem a99395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2484.g99395 ⟨trivial, a99394, trivial, trivial, trivial⟩

theorem a99396 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2484.g99396 ⟨a99395, trivial, trivial⟩

theorem a99397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2484.g99397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99398 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2484.g99398 ⟨a99397, a99396, trivial⟩

theorem a99399 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2484.g99399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99400 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2485.g99400 ⟨a99399, a99398, trivial⟩

theorem a99401 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2485.g99401 ⟨a99400, trivial⟩

theorem a99402 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2485.g99402 ⟨trivial, trivial, trivial, trivial⟩

theorem a99403 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2485.g99403 ⟨trivial, trivial, trivial, a99402, trivial⟩

theorem a99404 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2485.g99404 ⟨trivial, trivial, trivial, trivial⟩

theorem a99405 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2485.g99405 ⟨trivial, trivial, a99404, trivial⟩

theorem a99406 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2485.g99406 ⟨trivial, trivial, a99405, trivial, trivial⟩

theorem a99407 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2485.g99407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99408 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2485.g99408 ⟨trivial, trivial, trivial, trivial⟩

theorem a99409 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2485.g99409 ⟨trivial, a99408, trivial⟩

theorem a99410 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2485.g99410 ⟨trivial, a99409, trivial, trivial, trivial⟩

theorem a99411 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2485.g99411 ⟨trivial, a99410, trivial⟩

theorem a99412 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2485.g99412 ⟨trivial, a99411, a99407, trivial⟩

theorem a99413 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2485.g99413 ⟨trivial, trivial, trivial, trivial⟩

theorem a99414 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2485.g99414 ⟨a99413, trivial⟩

theorem a99415 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2485.g99415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99416 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2485.g99416 ⟨a99415, a99414, a99412, a99406, trivial, trivial, trivial, trivial, a99403, trivial⟩

theorem a99417 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2485.g99417 ⟨a99416, a99401, a99393, a99369, trivial, trivial, a99365, trivial⟩

theorem a99418 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2485.g99418 ⟨a99417, a99351, a99290, trivial⟩

theorem a99419 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2485.g99419 ⟨trivial, trivial, trivial⟩

theorem a99420 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2485.g99420 ⟨trivial, trivial, trivial⟩

theorem a99421 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2485.g99421 ⟨trivial, a99420, trivial⟩

theorem a99422 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2485.g99422 ⟨a99421, trivial⟩

theorem a99423 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2485.g99423 ⟨trivial, a99422, trivial, trivial⟩

theorem a99424 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2485.g99424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99425 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2485.g99425 ⟨a99424, a99423, a99419, trivial⟩

theorem a99426 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2485.g99426 ⟨trivial, a99425, trivial⟩

theorem a99427 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2485.g99427 ⟨a99426, a99418, trivial⟩

theorem a99428 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2485.g99428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99429 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2485.g99429 ⟨trivial, trivial, a99428, trivial, trivial⟩

theorem a99430 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2485.g99430 ⟨trivial, a99429, trivial, trivial⟩

theorem a99431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2485.g99431 ⟨a99430, trivial, trivial⟩

theorem a99432 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2485.g99432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99433 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2485.g99433 ⟨a99432, a99431, trivial⟩

theorem a99434 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2485.g99434 ⟨trivial, trivial, trivial⟩

theorem a99435 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2485.g99435 ⟨trivial, trivial, trivial⟩

theorem a99436 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2485.g99436 ⟨trivial, a99435, trivial⟩

theorem a99437 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2485.g99437 ⟨trivial, a99436, trivial⟩

theorem a99438 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2485.g99438 ⟨trivial, a99437, trivial, a99434, trivial⟩

theorem a99439 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2485.g99439 ⟨trivial, trivial, trivial⟩

theorem a99440 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99440 ⟨trivial, a99439, trivial⟩

theorem a99441 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99441 ⟨trivial, a99440, trivial⟩

theorem a99442 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2486.g99442 ⟨trivial, a99441, trivial, a99438, trivial, trivial⟩

theorem a99443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2486.g99443 ⟨trivial, trivial, trivial, trivial⟩

theorem a99444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2486.g99444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99445 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2486.g99445 ⟨a99444, a99443, trivial⟩

theorem a99446 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2486.g99446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99447 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2486.g99447 ⟨trivial, trivial, a99446, trivial⟩

theorem a99448 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2486.g99448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99449 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2486.g99449 ⟨a99448, a99447, trivial, trivial, trivial, trivial⟩

theorem a99450 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2486.g99450 ⟨a99449, a99445, trivial⟩

theorem a99451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2486.g99451 ⟨trivial, trivial, trivial, trivial⟩

theorem a99452 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2486.g99452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99453 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2486.g99453 ⟨a99452, trivial, trivial, trivial, trivial, a99451, trivial⟩

theorem a99454 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2486.g99454 ⟨a99453, a99450, trivial⟩

theorem a99455 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99455 ⟨trivial, a99454, trivial⟩

theorem a99456 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2486.g99456 ⟨trivial, trivial, trivial⟩

theorem a99457 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2486.g99457 ⟨trivial, trivial, a99456, trivial⟩

theorem a99458 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2486.g99458 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99459 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2486.g99459 ⟨trivial, trivial, trivial, a99458, trivial, trivial⟩

theorem a99460 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2486.g99460 ⟨trivial, trivial, trivial⟩

theorem a99461 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99461 ⟨trivial, a99460, trivial⟩

theorem a99462 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2486.g99462 ⟨trivial, trivial, a99461, trivial⟩

theorem a99463 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99463 ⟨trivial, a99462, trivial⟩

theorem a99464 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2486.g99464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99465 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block2486.g99465 ⟨a99464, a99463, trivial, trivial, a99459, trivial, trivial, trivial, a99457, trivial⟩

theorem a99466 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2486.g99466 ⟨a99465, a99455, a99442, a99433, trivial⟩

theorem a99467 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2486.g99467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99468 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2486.g99468 ⟨trivial, trivial, trivial, trivial⟩

theorem a99469 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2486.g99469 ⟨trivial, trivial, trivial, trivial⟩

theorem a99470 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2486.g99470 ⟨trivial, trivial, a99469, trivial⟩

theorem a99471 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2486.g99471 ⟨trivial, trivial, trivial, trivial⟩

theorem a99472 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99472 ⟨trivial, a99471, trivial⟩

theorem a99473 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2486.g99473 ⟨trivial, a99472, a99470, a99468, trivial⟩

theorem a99474 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2486.g99474 ⟨trivial, trivial, trivial⟩

theorem a99475 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2486.g99475 ⟨trivial, trivial, trivial⟩

theorem a99476 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2486.g99476 ⟨trivial, a99475, trivial⟩

theorem a99477 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2486.g99477 ⟨trivial, a99476, a99474, trivial⟩

theorem a99478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2486.g99478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99479 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2486.g99479 ⟨a99478, trivial, trivial⟩

theorem a99480 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2487.g99480 ⟨trivial, trivial, trivial⟩

theorem a99481 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2487.g99481 ⟨trivial, a99480, a99479, trivial⟩

theorem a99482 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99482 ⟨trivial, a99481, trivial⟩

theorem a99483 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2487.g99483 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99484 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99484 ⟨trivial, a99483, trivial⟩

theorem a99485 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2487.g99485 ⟨trivial, a99484, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99486 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2487.g99486 ⟨a99485, a99482, trivial, a99477, trivial⟩

theorem a99487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2487.g99487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2487.g99488 ⟨a99487, trivial, trivial⟩

theorem a99489 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2487.g99489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2487.g99490 ⟨a99489, trivial, trivial⟩

theorem a99491 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2487.g99491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99492 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2487.g99492 ⟨a99491, a99490, trivial⟩

theorem a99493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99493 ⟨trivial, a99492, trivial⟩

theorem a99494 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2487.g99494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99495 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2487.g99495 ⟨a99494, a99493, a99488, trivial⟩

theorem a99496 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2487.g99496 ⟨trivial, trivial, trivial, trivial⟩

theorem a99497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2487.g99497 ⟨trivial, a99496, trivial, trivial, trivial⟩

theorem a99498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2487.g99498 ⟨a99497, trivial, trivial⟩

theorem a99499 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2487.g99499 ⟨trivial, trivial, trivial, trivial⟩

theorem a99500 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2487.g99500 ⟨trivial, trivial, a99499, trivial⟩

theorem a99501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2487.g99501 ⟨trivial, trivial, a99500, trivial, trivial, trivial, trivial⟩

theorem a99502 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2487.g99502 ⟨a99501, a99498, trivial⟩

theorem a99503 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2487.g99503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2487.g99504 ⟨a99503, trivial, trivial⟩

theorem a99505 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99505 ⟨trivial, a99504, trivial⟩

theorem a99506 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2487.g99506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99507 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2487.g99507 ⟨a99506, a99505, a99502, trivial⟩

theorem a99508 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99508 ⟨trivial, a99507, trivial⟩

theorem a99509 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2487.g99509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99510 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2487.g99510 ⟨trivial, trivial, trivial, trivial⟩

theorem a99511 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2487.g99511 ⟨trivial, trivial, trivial, a99510, trivial⟩

theorem a99512 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99512 ⟨trivial, a99511, trivial⟩

theorem a99513 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2487.g99513 ⟨trivial, a99512, trivial, trivial, trivial, trivial, a99509, trivial⟩

theorem a99514 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2487.g99514 ⟨a99513, a99508, trivial, a99495, trivial⟩

theorem a99515 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2487.g99515 ⟨trivial, a99514, trivial⟩

theorem a99516 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2487.g99516 ⟨trivial, trivial, trivial, trivial⟩

theorem a99517 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2487.g99517 ⟨a99516, a99515, a99486, trivial⟩

theorem a99518 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2487.g99518 ⟨trivial, trivial, trivial, trivial⟩

theorem a99519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2487.g99519 ⟨a99518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
