module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0860
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0861
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0862
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0863
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0211
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0212
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0214

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a34400 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0860.g34400 ⟨a34399, trivial, trivial⟩

theorem a34401 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0860.g34401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34402 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0860.g34402 ⟨a34401, a34400, trivial⟩

theorem a34403 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34403 ⟨trivial, a34402, trivial⟩

theorem a34404 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0860.g34404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34405 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0860.g34405 ⟨a34404, a34403, trivial, a34398, trivial⟩

theorem a34406 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0860.g34406 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34407 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34407 ⟨trivial, a34406, trivial⟩

theorem a34408 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0860.g34408 ⟨a34407, trivial⟩

theorem a34409 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0860.g34409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34410 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34410 ⟨trivial, a34409, trivial⟩

theorem a34411 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0860.g34411 ⟨trivial, a34410, trivial, trivial⟩

theorem a34412 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0860.g34412 ⟨a34411, a34408, a34405, trivial⟩

theorem a34413 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0860.g34413 ⟨trivial, trivial, trivial⟩

theorem a34414 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0860.g34414 ⟨trivial, a34413, trivial, trivial⟩

theorem a34415 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34415 ⟨trivial, a34414, trivial⟩

theorem a34416 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0860.g34416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34417 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34417 ⟨trivial, trivial, trivial, trivial⟩

theorem a34418 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0860.g34418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34419 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0860.g34419 ⟨a34418, a34417, a34416, trivial, trivial⟩

theorem a34420 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0860.g34420 ⟨a34419, a34415, trivial⟩

theorem a34421 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0860.g34421 ⟨trivial, trivial, trivial⟩

theorem a34422 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0860.g34422 ⟨trivial, trivial, a34421, trivial⟩

theorem a34423 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34423 ⟨trivial, trivial, trivial, trivial⟩

theorem a34424 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34424 ⟨trivial, a34423, trivial⟩

theorem a34425 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34425 ⟨trivial, a34424, trivial⟩

theorem a34426 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0860.g34426 ⟨trivial, a34425, a34422, trivial⟩

theorem a34427 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0860.g34427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34428 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34428 ⟨trivial, trivial, trivial, trivial⟩

theorem a34429 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0860.g34429 ⟨trivial, trivial, a34428, trivial⟩

theorem a34430 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0860.g34430 ⟨trivial, a34429, trivial⟩

theorem a34431 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0860.g34431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34432 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 11 Block0860.g34432 ⟨a34431, a34430, trivial, a34427, trivial, trivial, trivial⟩

theorem a34433 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0860.g34433 ⟨a34432, a34426, a34420, trivial⟩

theorem a34434 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0860.g34434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34435 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0860.g34435 ⟨trivial, trivial, trivial⟩

theorem a34436 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34436 ⟨trivial, trivial, trivial, trivial⟩

theorem a34437 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0860.g34437 ⟨trivial, trivial, a34436, trivial⟩

theorem a34438 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0860.g34438 ⟨trivial, trivial, a34437, trivial⟩

theorem a34439 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0860.g34439 ⟨trivial, trivial, trivial, trivial⟩

theorem a34440 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0861.g34440 ⟨trivial, trivial, a34439, trivial⟩

theorem a34441 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34441 ⟨trivial, a34440, trivial⟩

theorem a34442 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0861.g34442 ⟨trivial, a34441, a34438, a34435, trivial⟩

theorem a34443 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0861.g34443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34444 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0861.g34444 ⟨a34443, trivial, trivial⟩

theorem a34445 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0861.g34445 ⟨trivial, trivial, trivial⟩

theorem a34446 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0861.g34446 ⟨trivial, a34445, trivial, trivial, trivial⟩

theorem a34447 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34447 ⟨trivial, a34446, trivial⟩

theorem a34448 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0861.g34448 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34449 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0861.g34449 ⟨trivial, trivial, trivial⟩

theorem a34450 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0861.g34450 ⟨trivial, trivial, a34449, trivial, trivial⟩

theorem a34451 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0861.g34451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34452 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0861.g34452 ⟨a34451, a34450, a34448, trivial, trivial, trivial⟩

theorem a34453 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0861.g34453 ⟨a34452, a34447, a34444, trivial⟩

theorem a34454 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34454 ⟨trivial, trivial, trivial, trivial⟩

theorem a34455 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34455 ⟨trivial, a34454, trivial⟩

theorem a34456 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34456 ⟨trivial, a34455, trivial⟩

theorem a34457 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34457 ⟨trivial, a34456, trivial⟩

theorem a34458 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0861.g34458 ⟨trivial, trivial, trivial⟩

theorem a34459 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34459 ⟨trivial, a34458, trivial⟩

theorem a34460 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0861.g34460 ⟨trivial, a34459, a34457, trivial, trivial⟩

theorem a34461 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34461 ⟨trivial, trivial, trivial, trivial⟩

theorem a34462 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0861.g34462 ⟨trivial, trivial, a34461, trivial⟩

theorem a34463 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0861.g34463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34464 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34464 ⟨trivial, a34463, trivial⟩

theorem a34465 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34465 ⟨trivial, a34464, trivial⟩

theorem a34466 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0861.g34466 ⟨trivial, trivial, a34465, trivial, trivial⟩

theorem a34467 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34467 ⟨trivial, trivial, trivial, trivial⟩

theorem a34468 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0861.g34468 ⟨trivial, trivial, a34467, trivial⟩

theorem a34469 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34469 ⟨trivial, a34468, trivial⟩

theorem a34470 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0861.g34470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34471 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0861.g34471 ⟨a34470, a34469, trivial, a34466, trivial, trivial, a34462, trivial⟩

theorem a34472 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0861.g34472 ⟨a34471, a34460, a34453, trivial⟩

theorem a34473 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0861.g34473 ⟨trivial, trivial, trivial, trivial⟩

theorem a34474 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0861.g34474 ⟨trivial, a34473, trivial⟩

theorem a34475 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0861.g34475 ⟨a34474, a34472, trivial⟩

theorem a34476 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0861.g34476 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34477 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0861.g34477 ⟨a34476, trivial, trivial, trivial⟩

theorem a34478 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0861.g34478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34479 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0861.g34479 ⟨a34478, trivial, a34477, trivial⟩

theorem a34480 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34480 ⟨trivial, trivial, trivial, trivial⟩

theorem a34481 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34482 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34482 ⟨trivial, a34481, trivial⟩

theorem a34483 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0862.g34483 ⟨trivial, a34482, a34480, trivial, trivial⟩

theorem a34484 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0862.g34484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34485 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0862.g34485 ⟨trivial, trivial, a34484, trivial⟩

theorem a34486 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34486 ⟨trivial, trivial, trivial, trivial⟩

theorem a34487 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34487 ⟨trivial, trivial, trivial, trivial⟩

theorem a34488 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0862.g34488 ⟨trivial, trivial, a34487, trivial⟩

theorem a34489 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34489 ⟨trivial, a34488, trivial⟩

theorem a34490 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0862.g34490 ⟨trivial, a34489, trivial, a34486, trivial⟩

theorem a34491 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34491 ⟨trivial, a34490, trivial⟩

theorem a34492 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0862.g34492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34493 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0862.g34493 ⟨a34492, a34491, a34485, a34483, trivial, trivial, trivial, a34479, trivial⟩

theorem a34494 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0862.g34494 ⟨a34493, a34475, a34442, a34434, a34433, trivial⟩

theorem a34495 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34495 ⟨trivial, trivial, trivial, trivial⟩

theorem a34496 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34496 ⟨trivial, a34495, trivial⟩

theorem a34497 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0862.g34497 ⟨trivial, a34496, trivial, trivial, trivial, trivial⟩

theorem a34498 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34498 ⟨trivial, a34497, trivial⟩

theorem a34499 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0862.g34499 ⟨a34498, a34494, trivial⟩

theorem a34500 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34500 ⟨trivial, trivial, trivial, trivial⟩

theorem a34501 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0862.g34501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34502 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34502 ⟨trivial, trivial, trivial, trivial⟩

theorem a34503 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0862.g34503 ⟨trivial, trivial, a34502, trivial⟩

theorem a34504 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34504 ⟨trivial, a34503, trivial⟩

theorem a34505 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0862.g34505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34506 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0862.g34506 ⟨a34505, a34504, a34501, trivial, a34500, trivial⟩

theorem a34507 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0862.g34507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34508 : GoodAt (mkPar 11 4) tab11 [1, 6, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0862.g34508 ⟨trivial, trivial, a34507, trivial⟩

theorem a34509 : GoodAt (mkPar 11 4) tab11 [0, 2, 6, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0862.g34509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34510 : GoodAt (mkPar 11 4) tab11 [2, 6, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34510 ⟨trivial, a34509, trivial⟩

theorem a34511 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0862.g34511 ⟨trivial, a34510, a34508, trivial, trivial⟩

theorem a34512 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0862.g34512 ⟨trivial, trivial, trivial, trivial⟩

theorem a34513 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0862.g34513 ⟨trivial, a34512, trivial⟩

theorem a34514 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0862.g34514 ⟨trivial, a34513, trivial, trivial, trivial, trivial⟩

theorem a34515 : GoodAt (mkPar 11 4) tab11 [7, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0862.g34515 ⟨trivial, trivial, a34514, trivial⟩

theorem a34516 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0862.g34516 ⟨trivial, trivial, trivial⟩

theorem a34517 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0862.g34517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34518 : GoodAt (mkPar 11 4) tab11 [0, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0862.g34518 ⟨a34517, trivial, trivial, a34516, trivial⟩

theorem a34519 : GoodAt (mkPar 11 4) tab11 [2, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0862.g34519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34520 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34520 ⟨trivial, trivial, trivial, trivial⟩

theorem a34521 : GoodAt (mkPar 11 4) tab11 [3, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0863.g34521 ⟨trivial, trivial, a34520, trivial⟩

theorem a34522 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34522 ⟨trivial, trivial, trivial, trivial⟩

theorem a34523 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0863.g34523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34524 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0863.g34524 ⟨a34523, trivial, a34522, trivial⟩

theorem a34525 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34526 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0863.g34526 ⟨trivial, trivial, a34525, trivial⟩

theorem a34527 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34527 ⟨trivial, a34526, trivial⟩

theorem a34528 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0863.g34528 ⟨trivial, a34527, trivial, trivial⟩

theorem a34529 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0863.g34529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34530 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0863.g34530 ⟨a34529, a34528, trivial, a34524, trivial⟩

theorem a34531 : GoodAt (mkPar 11 4) tab11 [4, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34531 ⟨trivial, a34530, trivial⟩

theorem a34532 : GoodAt (mkPar 11 4) tab11 [5, 0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0863.g34532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34533 : GoodAt (mkPar 11 4) tab11 [0, 8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0863.g34533 ⟨a34532, a34531, a34521, a34519, trivial, a34518, trivial⟩

theorem a34534 : GoodAt (mkPar 11 4) tab11 [8, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34534 ⟨trivial, a34533, trivial⟩

theorem a34535 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 8, 9, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34536 : GoodAt (mkPar 11 4) tab11 [5, 0, 8, 9, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0863.g34536 ⟨a34535, trivial⟩

theorem a34537 : GoodAt (mkPar 11 4) tab11 [0, 8, 9, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0863.g34537 ⟨a34536, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34538 : GoodAt (mkPar 11 4) tab11 [8, 9, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0863.g34538 ⟨a34537, trivial⟩

theorem a34539 : GoodAt (mkPar 11 4) tab11 [9, 6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 255 Block0863.g34539 ⟨a34538, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34540 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 10 62 Block0863.g34540 ⟨a34539, a34534, a34515, a34511, trivial, trivial, trivial, trivial, trivial, a34506, trivial⟩

theorem a34541 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0863.g34541 ⟨a34540, a34499, a34412, a34397, a34387, trivial, a34385, trivial⟩

theorem a34542 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0863.g34542 ⟨a34541, a34331, a33921, a33870, a33845, trivial⟩

theorem a34543 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0863.g34543 ⟨trivial, trivial, trivial⟩

theorem a34544 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34544 ⟨trivial, a34543, trivial⟩

theorem a34545 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34545 ⟨trivial, trivial, trivial, trivial⟩

theorem a34546 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0863.g34546 ⟨trivial, trivial, trivial⟩

theorem a34547 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0863.g34547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34548 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0863.g34548 ⟨a34547, a34546, trivial, trivial, a34545, trivial⟩

theorem a34549 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0863.g34549 ⟨a34548, a34544, trivial, trivial⟩

theorem a34550 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34550 ⟨trivial, trivial, trivial, trivial⟩

theorem a34551 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0863.g34551 ⟨a34550, trivial, a34549, trivial⟩

theorem a34552 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0863.g34552 ⟨trivial, trivial, trivial, trivial⟩

theorem a34553 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0863.g34553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34554 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0863.g34554 ⟨a34553, trivial, trivial, trivial, a34552, trivial⟩

theorem a34555 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0863.g34555 ⟨a34554, trivial, trivial, trivial⟩

theorem a34556 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0863.g34556 ⟨trivial, a34555, trivial⟩

theorem a34557 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0863.g34557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34558 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0863.g34558 ⟨a34557, a34556, a34551, trivial⟩

theorem a34559 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0863.g34559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
