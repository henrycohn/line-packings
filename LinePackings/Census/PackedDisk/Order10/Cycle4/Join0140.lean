module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0560
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0561
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0562
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0563
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0139

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a22400 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0560.g22400 ⟨a22399, a22392, a22391, trivial, trivial⟩

theorem a22401 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22401 ⟨trivial, a22400, trivial⟩

theorem a22402 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22402 ⟨trivial, trivial, trivial, trivial⟩

theorem a22403 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22403 ⟨trivial, a22402, trivial⟩

theorem a22404 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0560.g22404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22405 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0560.g22405 ⟨a22404, a22403, trivial, trivial, trivial, trivial⟩

theorem a22406 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22407 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22407 ⟨trivial, trivial, trivial, trivial⟩

theorem a22408 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0560.g22408 ⟨trivial, trivial, a22407, trivial⟩

theorem a22409 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22409 ⟨trivial, a22408, trivial⟩

theorem a22410 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0560.g22410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22411 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0560.g22411 ⟨a22410, a22409, trivial, trivial, trivial, trivial⟩

theorem a22412 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22412 ⟨trivial, a22411, trivial⟩

theorem a22413 : GoodAt (mkPar 10 4) tab10 [0, 7, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0560.g22413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22414 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0560.g22414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22415 : GoodAt (mkPar 10 4) tab10 [7, 7, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0560.g22415 ⟨a22414, trivial⟩

theorem a22416 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0560.g22416 ⟨a22415, trivial, trivial, trivial, trivial, trivial, trivial, a22413, trivial⟩

theorem a22417 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0560.g22417 ⟨a22416, a22412, trivial, a22406, trivial, trivial, trivial, a22405, trivial⟩

theorem a22418 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0560.g22418 ⟨a22417, a22401, a22390, trivial⟩

theorem a22419 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22420 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22421 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22421 ⟨trivial, a22420, trivial⟩

theorem a22422 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0560.g22422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22423 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0560.g22423 ⟨a22422, a22421, a22419, trivial⟩

theorem a22424 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22424 ⟨trivial, trivial, trivial, trivial⟩

theorem a22425 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22425 ⟨trivial, a22424, trivial⟩

theorem a22426 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0560.g22426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22427 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0560.g22427 ⟨a22426, a22425, trivial, trivial, trivial, trivial⟩

theorem a22428 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22428 ⟨trivial, trivial, trivial, trivial⟩

theorem a22429 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22429 ⟨trivial, a22428, trivial⟩

theorem a22430 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0560.g22430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22431 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0560.g22431 ⟨a22430, a22429, trivial, trivial, trivial, trivial⟩

theorem a22432 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22432 ⟨trivial, a22431, trivial⟩

theorem a22433 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0560.g22433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22434 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0560.g22434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22435 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22435 ⟨trivial, a22434, trivial⟩

theorem a22436 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0560.g22436 ⟨trivial, a22435, trivial, trivial, trivial, trivial, a22433, trivial⟩

theorem a22437 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0560.g22437 ⟨a22436, a22432, a22427, trivial⟩

theorem a22438 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22438 ⟨trivial, a22437, trivial⟩

theorem a22439 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22439 ⟨trivial, trivial, trivial, trivial⟩

theorem a22440 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0561.g22440 ⟨a22439, a22438, a22423, trivial⟩

theorem a22441 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22441 ⟨trivial, trivial, trivial, trivial⟩

theorem a22442 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22442 ⟨trivial, trivial, trivial, trivial⟩

theorem a22443 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0561.g22443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22444 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0561.g22444 ⟨a22443, trivial, a22442, trivial⟩

theorem a22445 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22445 ⟨trivial, a22444, trivial⟩

theorem a22446 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22446 ⟨trivial, trivial, trivial, trivial⟩

theorem a22447 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22448 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22448 ⟨trivial, a22447, trivial⟩

theorem a22449 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0561.g22449 ⟨trivial, a22448, trivial, trivial, trivial, trivial, a22446, trivial⟩

theorem a22450 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0561.g22450 ⟨a22449, a22445, a22441, trivial, trivial, trivial⟩

theorem a22451 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22451 ⟨trivial, trivial, trivial, trivial⟩

theorem a22452 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22452 ⟨trivial, a22451, trivial⟩

theorem a22453 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0561.g22453 ⟨trivial, a22452, trivial, trivial, trivial, trivial, trivial⟩

theorem a22454 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22455 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22455 ⟨trivial, a22454, trivial⟩

theorem a22456 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0561.g22456 ⟨trivial, a22455, trivial, trivial, trivial, trivial, trivial⟩

theorem a22457 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22457 ⟨trivial, a22456, trivial⟩

theorem a22458 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0561.g22458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22459 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0561.g22459 ⟨a22458, a22457, trivial, trivial, trivial, trivial, a22453, trivial⟩

theorem a22460 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0561.g22460 ⟨a22459, a22450, trivial⟩

theorem a22461 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22461 ⟨trivial, a22460, trivial⟩

theorem a22462 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22462 ⟨trivial, trivial, trivial, trivial⟩

theorem a22463 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22463 ⟨trivial, a22462, trivial⟩

theorem a22464 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0561.g22464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22465 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0561.g22465 ⟨a22464, a22463, trivial, trivial, trivial, trivial⟩

theorem a22466 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22466 ⟨trivial, trivial, trivial, trivial⟩

theorem a22467 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22467 ⟨trivial, a22466, trivial⟩

theorem a22468 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0561.g22468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22469 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0561.g22469 ⟨a22468, a22467, trivial, trivial, trivial, trivial⟩

theorem a22470 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22470 ⟨trivial, a22469, trivial⟩

theorem a22471 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0561.g22471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22472 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0561.g22472 ⟨a22471, a22470, trivial, a22465, trivial⟩

theorem a22473 : GoodAt (mkPar 10 4) tab10 [3, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22473 ⟨trivial, trivial, trivial, trivial⟩

theorem a22474 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22474 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22475 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0561.g22475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22476 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0561.g22476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22477 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22477 ⟨trivial, a22476, trivial⟩

theorem a22478 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0561.g22478 ⟨trivial, a22477, trivial, a22475, trivial⟩

theorem a22479 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22479 ⟨trivial, a22478, trivial⟩

theorem a22480 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0562.g22480 ⟨trivial, a22479, a22474, trivial⟩

theorem a22481 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22481 ⟨trivial, trivial, trivial, trivial⟩

theorem a22482 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22482 ⟨trivial, a22481, trivial⟩

theorem a22483 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0562.g22483 ⟨trivial, a22482, trivial, trivial, trivial, trivial, trivial⟩

theorem a22484 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0562.g22484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22485 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22485 ⟨trivial, a22484, trivial⟩

theorem a22486 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0562.g22486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22487 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0562.g22487 ⟨a22486, a22485, a22483, trivial⟩

theorem a22488 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22488 ⟨trivial, a22487, trivial⟩

theorem a22489 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22490 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0562.g22490 ⟨a22489, trivial⟩

theorem a22491 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0562.g22491 ⟨a22490, trivial, trivial, trivial, trivial⟩

theorem a22492 : GoodAt (mkPar 10 4) tab10 [4, 6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0562.g22492 ⟨trivial, trivial, trivial⟩

theorem a22493 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22493 ⟨trivial, trivial, trivial, trivial⟩

theorem a22494 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0562.g22494 ⟨a22493, trivial⟩

theorem a22495 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0562.g22495 ⟨a22494, a22492, trivial, trivial, trivial, a22491, trivial⟩

theorem a22496 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0562.g22496 ⟨a22495, a22488, a22480, a22473, trivial, trivial, a22472, trivial⟩

theorem a22497 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0562.g22497 ⟨a22496, a22461, a22440, trivial, trivial, a22418, trivial⟩

theorem a22498 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0562.g22498 ⟨a22497, a22377, trivial⟩

theorem a22499 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0562.g22499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22500 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0562.g22500 ⟨a22499, trivial, trivial, trivial⟩

theorem a22501 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22502 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0562.g22502 ⟨a22501, a22500, trivial⟩

theorem a22503 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22503 ⟨trivial, trivial, trivial, trivial⟩

theorem a22504 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22504 ⟨trivial, trivial, trivial, trivial⟩

theorem a22505 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block0562.g22505 ⟨trivial, trivial, a22504, trivial, trivial, a22503, trivial⟩

theorem a22506 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0562.g22506 ⟨a22505, a22502, trivial⟩

theorem a22507 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22507 ⟨trivial, a22506, trivial⟩

theorem a22508 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0562.g22508 ⟨a22507, a22498, trivial⟩

theorem a22509 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0562.g22509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22510 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0562.g22510 ⟨trivial, trivial, trivial, a22509, trivial⟩

theorem a22511 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22511 ⟨trivial, trivial, trivial, trivial⟩

theorem a22512 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0562.g22512 ⟨trivial, trivial, a22511, trivial⟩

theorem a22513 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0562.g22513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22514 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22514 ⟨trivial, trivial, trivial, trivial⟩

theorem a22515 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22516 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0562.g22516 ⟨trivial, trivial, trivial, trivial, a22515, trivial⟩

theorem a22517 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22517 ⟨trivial, a22516, trivial⟩

theorem a22518 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22519 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0562.g22519 ⟨a22518, a22517, a22514, a22513, trivial, trivial⟩

theorem a22520 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0563.g22520 ⟨a22519, a22512, a22510, trivial⟩

theorem a22521 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0563.g22521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22522 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0563.g22522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22523 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0563.g22523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22524 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0563.g22524 ⟨a22523, a22522, trivial, trivial, a22521, trivial⟩

theorem a22525 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0563.g22525 ⟨a22524, a22520, trivial⟩

theorem a22526 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0563.g22526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22527 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0563.g22527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22528 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0563.g22528 ⟨a22527, a22526, trivial, trivial, trivial⟩

theorem a22529 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0563.g22529 ⟨trivial, trivial, trivial⟩

theorem a22530 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0563.g22530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22531 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0563.g22531 ⟨a22530, a22529, a22528, trivial⟩

theorem a22532 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0563.g22532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22533 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block0563.g22533 ⟨trivial, trivial, trivial, a22532, trivial, trivial⟩

theorem a22534 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0563.g22534 ⟨trivial, trivial, trivial⟩

theorem a22535 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0563.g22535 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22536 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22536 ⟨trivial, a22535, trivial⟩

theorem a22537 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22537 ⟨trivial, a22536, trivial⟩

theorem a22538 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0563.g22538 ⟨trivial, a22537, trivial, a22534, trivial⟩

theorem a22539 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0563.g22539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22540 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22540 ⟨trivial, a22539, trivial⟩

theorem a22541 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0563.g22541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22542 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0563.g22542 ⟨a22541, a22540, trivial, trivial, trivial, trivial⟩

theorem a22543 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0563.g22543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22544 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0563.g22544 ⟨a22543, a22542, trivial⟩

theorem a22545 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22545 ⟨trivial, a22544, trivial⟩

theorem a22546 : GoodAt (mkPar 10 4) tab10 [0, 6, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0563.g22546 ⟨trivial, trivial, trivial, trivial⟩

theorem a22547 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0563.g22547 ⟨trivial, trivial, trivial⟩

theorem a22548 : GoodAt (mkPar 10 4) tab10 [7, 6, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0563.g22548 ⟨a22547, trivial⟩

theorem a22549 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0563.g22549 ⟨a22548, trivial, trivial, trivial, trivial, trivial, trivial, a22546, trivial⟩

theorem a22550 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0563.g22550 ⟨a22549, a22545, a22538, a22533, trivial, trivial, a22531, trivial⟩

theorem a22551 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0563.g22551 ⟨a22550, a22525, trivial⟩

theorem a22552 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0563.g22552 ⟨trivial, trivial, trivial, trivial⟩

theorem a22553 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22553 ⟨trivial, a22552, trivial⟩

theorem a22554 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0563.g22554 ⟨trivial, trivial, a22553, trivial⟩

theorem a22555 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0563.g22555 ⟨trivial, trivial, trivial, trivial⟩

theorem a22556 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22556 ⟨trivial, a22555, trivial⟩

theorem a22557 : GoodAt (mkPar 10 4) tab10 [2, 2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22557 ⟨trivial, a22556, trivial⟩

theorem a22558 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0563.g22558 ⟨trivial, a22557, a22554, trivial, trivial⟩

theorem a22559 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0563.g22559 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
