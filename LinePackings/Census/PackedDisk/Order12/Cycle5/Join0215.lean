module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0860
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0861
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0862
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0863
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0214

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a34400 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0860.g34400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34401 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0860.g34401 ⟨a34400, trivial, trivial, trivial⟩

theorem a34402 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34402 ⟨trivial, a34401, trivial⟩

theorem a34403 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0860.g34403 ⟨trivial, a34402, trivial, a34399, trivial⟩

theorem a34404 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0860.g34404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34405 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0860.g34405 ⟨a34404, trivial, trivial, trivial⟩

theorem a34406 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34406 ⟨trivial, a34405, trivial⟩

theorem a34407 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0860.g34407 ⟨trivial, a34406, a34403, trivial⟩

theorem a34408 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34409 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34410 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0860.g34410 ⟨trivial, trivial, trivial, a34409, trivial⟩

theorem a34411 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34412 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34412 ⟨trivial, trivial, trivial, trivial⟩

theorem a34413 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34413 ⟨trivial, a34412, trivial⟩

theorem a34414 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0860.g34414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34415 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0860.g34415 ⟨a34414, a34413, a34411, a34410, trivial, trivial, trivial, a34408, trivial⟩

theorem a34416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0860.g34416 ⟨a34415, a34407, trivial, trivial⟩

theorem a34417 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34417 ⟨trivial, trivial, trivial, trivial⟩

theorem a34418 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0860.g34418 ⟨trivial, trivial, a34417, trivial⟩

theorem a34419 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0860.g34419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34420 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0860.g34420 ⟨a34419, trivial, trivial, trivial⟩

theorem a34421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0860.g34421 ⟨trivial, trivial, a34420, trivial⟩

theorem a34422 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0860.g34422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34423 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0860.g34423 ⟨a34422, trivial, trivial, trivial⟩

theorem a34424 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34424 ⟨trivial, a34423, trivial⟩

theorem a34425 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0860.g34425 ⟨trivial, a34424, a34421, trivial⟩

theorem a34426 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34427 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34427 ⟨trivial, a34426, trivial⟩

theorem a34428 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34428 ⟨trivial, trivial, trivial, trivial⟩

theorem a34429 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0860.g34429 ⟨trivial, trivial, trivial, a34428, trivial⟩

theorem a34430 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34430 ⟨trivial, trivial, trivial, trivial⟩

theorem a34431 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34432 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0860.g34432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34433 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 78 Block0860.g34433 ⟨a34432, trivial, a34431, a34430, trivial, trivial, trivial, a34429, trivial⟩

theorem a34434 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0860.g34434 ⟨a34433, a34427, trivial, trivial⟩

theorem a34435 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34435 ⟨trivial, a34434, trivial⟩

theorem a34436 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34437 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34437 ⟨trivial, trivial, trivial, trivial⟩

theorem a34438 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34439 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34439 ⟨trivial, a34438, trivial⟩

theorem a34440 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block0861.g34440 ⟨trivial, a34439, trivial, a34437, trivial, trivial, trivial, a34436, trivial⟩

theorem a34441 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0861.g34441 ⟨a34440, a34435, a34425, trivial, trivial⟩

theorem a34442 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34442 ⟨trivial, a34441, trivial⟩

theorem a34443 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0861.g34443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34444 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34444 ⟨trivial, trivial, trivial, trivial⟩

theorem a34445 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34445 ⟨trivial, a34444, trivial⟩

theorem a34446 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0861.g34446 ⟨trivial, a34445, a34443, trivial, trivial⟩

theorem a34447 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0861.g34447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34448 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34448 ⟨trivial, a34447, trivial⟩

theorem a34449 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0861.g34449 ⟨trivial, a34448, trivial, trivial, trivial, trivial⟩

theorem a34450 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34450 ⟨trivial, a34449, trivial⟩

theorem a34451 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0861.g34451 ⟨trivial, a34450, trivial, trivial, trivial, trivial, a34446, trivial⟩

theorem a34452 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0861.g34452 ⟨a34451, a34442, a34418, trivial, trivial, a34416, trivial⟩

theorem a34453 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0861.g34453 ⟨a34452, a34397, a34300, trivial⟩

theorem a34454 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34454 ⟨trivial, trivial, trivial, trivial⟩

theorem a34455 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0861.g34455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34456 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0861.g34456 ⟨a34455, trivial, trivial, trivial, a34454, trivial⟩

theorem a34457 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0861.g34457 ⟨a34456, trivial, trivial, trivial⟩

theorem a34458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34458 ⟨trivial, a34457, trivial⟩

theorem a34459 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34459 ⟨trivial, trivial, trivial, trivial⟩

theorem a34460 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0861.g34460 ⟨a34459, a34458, trivial⟩

theorem a34461 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0861.g34461 ⟨trivial, trivial, trivial⟩

theorem a34462 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0861.g34462 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34463 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0861.g34463 ⟨a34462, a34461, trivial⟩

theorem a34464 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0861.g34464 ⟨trivial, trivial, trivial⟩

theorem a34465 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0861.g34465 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34466 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0861.g34466 ⟨trivial, trivial, a34465, trivial⟩

theorem a34467 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34467 ⟨trivial, trivial, trivial, trivial⟩

theorem a34468 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34468 ⟨trivial, a34467, trivial⟩

theorem a34469 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0861.g34469 ⟨trivial, a34468, trivial, trivial, trivial, trivial, a34466, trivial⟩

theorem a34470 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block0861.g34470 ⟨a34469, trivial, a34464, a34463, trivial⟩

theorem a34471 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0861.g34471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34472 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0861.g34472 ⟨a34471, trivial, trivial, trivial, trivial⟩

theorem a34473 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34473 ⟨trivial, a34472, trivial⟩

theorem a34474 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34474 ⟨trivial, a34473, trivial⟩

theorem a34475 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0861.g34475 ⟨trivial, trivial, trivial⟩

theorem a34476 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34476 ⟨trivial, trivial, trivial, trivial⟩

theorem a34477 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0861.g34477 ⟨trivial, trivial, trivial, trivial, trivial, a34476, trivial⟩

theorem a34478 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0861.g34478 ⟨a34477, trivial, a34475, trivial⟩

theorem a34479 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34479 ⟨trivial, a34478, trivial⟩

theorem a34480 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34480 ⟨trivial, trivial, trivial, trivial⟩

theorem a34481 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34481 ⟨trivial, trivial, trivial, trivial⟩

theorem a34482 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34482 ⟨trivial, a34481, trivial⟩

theorem a34483 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0862.g34483 ⟨trivial, a34482, trivial, trivial, a34480, trivial⟩

theorem a34484 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0862.g34484 ⟨trivial, trivial, trivial⟩

theorem a34485 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34486 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34486 ⟨trivial, a34485, trivial⟩

theorem a34487 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0862.g34487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34488 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0862.g34488 ⟨a34487, a34486, a34484, trivial, trivial, trivial, a34483, trivial⟩

theorem a34489 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0862.g34489 ⟨a34488, a34479, a34474, trivial, trivial, trivial, a34470, trivial⟩

theorem a34490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0862.g34490 ⟨a34489, a34460, trivial, trivial⟩

theorem a34491 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0862.g34491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34492 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0862.g34492 ⟨a34491, trivial, trivial, trivial⟩

theorem a34493 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34493 ⟨trivial, a34492, trivial⟩

theorem a34494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0862.g34494 ⟨a34493, a34490, trivial⟩

theorem a34495 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0862.g34495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34496 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0862.g34496 ⟨a34495, trivial, trivial, trivial⟩

theorem a34497 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0862.g34497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34498 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0862.g34498 ⟨a34497, trivial, trivial, trivial⟩

theorem a34499 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34499 ⟨trivial, a34498, trivial⟩

theorem a34500 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0862.g34500 ⟨trivial, a34499, a34496, trivial⟩

theorem a34501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0862.g34501 ⟨a34500, a34494, trivial⟩

theorem a34502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34503 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0862.g34503 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34504 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0862.g34504 ⟨a34503, a34502, trivial⟩

theorem a34505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34506 ⟨trivial, a34505, trivial⟩

theorem a34507 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0862.g34507 ⟨a34506, trivial⟩

theorem a34508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34509 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34509 ⟨trivial, a34508, trivial⟩

theorem a34510 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0862.g34510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34511 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block0862.g34511 ⟨a34510, trivial, a34509, a34507, trivial⟩

theorem a34512 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34512 ⟨trivial, trivial, trivial, trivial⟩

theorem a34513 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34513 ⟨trivial, a34512, trivial⟩

theorem a34514 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34515 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0862.g34515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34514, trivial⟩

theorem a34516 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0862.g34516 ⟨a34515, a34513, trivial, trivial, trivial, trivial, a34511, trivial⟩

theorem a34517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0862.g34517 ⟨a34516, a34504, trivial, trivial⟩

theorem a34518 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0862.g34518 ⟨trivial, trivial, trivial⟩

theorem a34519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34519 ⟨trivial, trivial, trivial, trivial⟩

theorem a34520 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0863.g34520 ⟨trivial, trivial, trivial⟩

theorem a34521 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34521 ⟨trivial, trivial, trivial, trivial⟩

theorem a34522 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0863.g34522 ⟨trivial, trivial, trivial, trivial, trivial, a34521, trivial⟩

theorem a34523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0863.g34523 ⟨a34522, trivial, a34520, trivial⟩

theorem a34524 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34524 ⟨trivial, a34523, trivial⟩

theorem a34525 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34526 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34527 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34527 ⟨trivial, a34526, trivial⟩

theorem a34528 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0863.g34528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34529 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0863.g34529 ⟨a34528, a34527, trivial, trivial, trivial, trivial, trivial, a34525, trivial⟩

theorem a34530 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0863.g34530 ⟨a34529, a34524, a34519, trivial, trivial⟩

theorem a34531 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34531 ⟨trivial, a34530, trivial⟩

theorem a34532 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34532 ⟨trivial, trivial, trivial, trivial⟩

theorem a34533 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0863.g34533 ⟨a34532, a34531, trivial⟩

theorem a34534 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34535 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0863.g34535 ⟨trivial, trivial, a34534, trivial⟩

theorem a34536 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0863.g34536 ⟨trivial, trivial, trivial⟩

theorem a34537 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0863.g34537 ⟨trivial, trivial, trivial, a34536, trivial⟩

theorem a34538 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34538 ⟨trivial, trivial, trivial, trivial⟩

theorem a34539 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34539 ⟨trivial, trivial, trivial, trivial⟩

theorem a34540 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34540 ⟨trivial, a34539, trivial⟩

theorem a34541 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0863.g34541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34542 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0863.g34542 ⟨a34541, a34540, trivial, a34538, trivial, trivial, trivial, a34537, trivial⟩

theorem a34543 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0863.g34543 ⟨a34542, a34535, trivial, trivial⟩

theorem a34544 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34544 ⟨trivial, a34543, trivial⟩

theorem a34545 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34545 ⟨trivial, trivial, trivial, trivial⟩

theorem a34546 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34546 ⟨trivial, trivial, trivial, trivial⟩

theorem a34547 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34547 ⟨trivial, a34546, trivial⟩

theorem a34548 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0863.g34548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34549 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0863.g34549 ⟨a34548, a34547, a34545, trivial, trivial⟩

theorem a34550 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34551 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34551 ⟨trivial, a34550, trivial⟩

theorem a34552 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0863.g34552 ⟨trivial, a34551, trivial, trivial, trivial, trivial⟩

theorem a34553 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34553 ⟨trivial, a34552, trivial⟩

theorem a34554 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34554 ⟨trivial, a34553, trivial⟩

theorem a34555 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34555 ⟨trivial, trivial, trivial, trivial⟩

theorem a34556 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34556 ⟨trivial, a34555, trivial⟩

theorem a34557 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0863.g34557 ⟨trivial, a34556, trivial, trivial, trivial⟩

theorem a34558 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34558 ⟨trivial, a34557, trivial⟩

theorem a34559 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0863.g34559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
