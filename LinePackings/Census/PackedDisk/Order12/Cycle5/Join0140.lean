module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0560
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0561
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0562
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0563
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0139

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a22400 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0560.g22400 ⟨trivial, trivial, a22399, trivial⟩

theorem a22401 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0560.g22401 ⟨trivial, trivial, a22400, trivial⟩

theorem a22402 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22402 ⟨trivial, a22401, trivial⟩

theorem a22403 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0560.g22403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22404 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0560.g22404 ⟨a22403, a22402, trivial, trivial, trivial, trivial, a22397, trivial⟩

theorem a22405 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0560.g22405 ⟨a22404, a22395, trivial, trivial⟩

theorem a22406 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22406 ⟨trivial, a22405, trivial⟩

theorem a22407 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0560.g22407 ⟨trivial, trivial, trivial⟩

theorem a22408 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22408 ⟨trivial, a22407, trivial⟩

theorem a22409 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0560.g22409 ⟨trivial, trivial, a22408, trivial⟩

theorem a22410 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22410 ⟨trivial, a22409, trivial⟩

theorem a22411 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0560.g22411 ⟨trivial, a22410, trivial, trivial, trivial⟩

theorem a22412 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0560.g22412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22413 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0560.g22413 ⟨a22412, trivial⟩

theorem a22414 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0560.g22414 ⟨trivial, a22413, trivial, trivial⟩

theorem a22415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0560.g22415 ⟨trivial, trivial, trivial⟩

theorem a22416 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22416 ⟨trivial, a22415, trivial⟩

theorem a22417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0560.g22417 ⟨trivial, trivial, a22416, trivial⟩

theorem a22418 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22418 ⟨trivial, a22417, trivial⟩

theorem a22419 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0560.g22419 ⟨trivial, a22418, trivial, trivial, trivial⟩

theorem a22420 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22420 ⟨trivial, a22419, trivial⟩

theorem a22421 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 174 Block0560.g22421 ⟨trivial, a22420, trivial, a22414, trivial, trivial, trivial, a22411, trivial⟩

theorem a22422 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0560.g22422 ⟨a22421, a22406, trivial, a22384, a22374, trivial, trivial, a22365, trivial⟩

theorem a22423 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0560.g22423 ⟨a22422, a22351, a22297, trivial, trivial, a22284, trivial⟩

theorem a22424 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0560.g22424 ⟨a22423, trivial, trivial⟩

theorem a22425 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0560.g22425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22426 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0560.g22426 ⟨a22425, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0560.g22427 ⟨a22426, trivial, trivial, trivial⟩

theorem a22428 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0560.g22428 ⟨trivial, trivial, trivial⟩

theorem a22429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0560.g22429 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22430 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0560.g22430 ⟨a22429, trivial, trivial⟩

theorem a22431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0560.g22431 ⟨trivial, trivial, a22430, trivial⟩

theorem a22432 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0560.g22432 ⟨trivial, trivial, trivial, trivial⟩

theorem a22433 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22433 ⟨trivial, a22432, trivial⟩

theorem a22434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0560.g22434 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22435 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0560.g22435 ⟨a22434, trivial, trivial⟩

theorem a22436 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22436 ⟨trivial, a22435, trivial⟩

theorem a22437 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0560.g22437 ⟨trivial, a22436, trivial⟩

theorem a22438 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0560.g22438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22439 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0560.g22439 ⟨trivial, trivial, trivial, trivial⟩

theorem a22440 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22440 ⟨trivial, a22439, trivial⟩

theorem a22441 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0561.g22441 ⟨trivial, a22440, trivial, trivial, trivial, trivial, trivial, trivial, a22438, trivial⟩

theorem a22442 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0561.g22442 ⟨a22441, a22437, a22433, trivial, trivial, a22431, trivial⟩

theorem a22443 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0561.g22443 ⟨a22442, trivial, trivial⟩

theorem a22444 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22444 ⟨trivial, a22443, trivial⟩

theorem a22445 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0561.g22445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22446 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0561.g22446 ⟨a22445, trivial, trivial, trivial, trivial⟩

theorem a22447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0561.g22447 ⟨trivial, trivial, trivial⟩

theorem a22448 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22448 ⟨trivial, a22447, trivial⟩

theorem a22449 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0561.g22449 ⟨trivial, trivial, trivial⟩

theorem a22450 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0561.g22450 ⟨trivial, a22449, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22451 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0561.g22451 ⟨a22450, a22448, trivial, trivial⟩

theorem a22452 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22452 ⟨trivial, a22451, trivial⟩

theorem a22453 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0561.g22453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22454 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0561.g22454 ⟨a22453, a22452, trivial, trivial, trivial, trivial, trivial, trivial, a22446, trivial⟩

theorem a22455 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0561.g22455 ⟨a22454, a22444, a22428, trivial, trivial, a22427, trivial⟩

theorem a22456 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0561.g22456 ⟨a22455, trivial, trivial⟩

theorem a22457 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0561.g22457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22458 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0561.g22458 ⟨a22457, trivial, trivial⟩

theorem a22459 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22459 ⟨trivial, a22458, trivial⟩

theorem a22460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0561.g22460 ⟨a22459, a22456, trivial⟩

theorem a22461 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0561.g22461 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22462 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0561.g22462 ⟨a22461, trivial, trivial⟩

theorem a22463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22463 ⟨trivial, a22462, trivial⟩

theorem a22464 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22464 ⟨trivial, a22463, trivial⟩

theorem a22465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0561.g22465 ⟨trivial, trivial, a22464, trivial⟩

theorem a22466 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0561.g22466 ⟨trivial, trivial, trivial, trivial⟩

theorem a22467 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22467 ⟨trivial, a22466, trivial⟩

theorem a22468 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0561.g22468 ⟨trivial, trivial, trivial⟩

theorem a22469 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22469 ⟨trivial, a22468, trivial⟩

theorem a22470 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22470 ⟨trivial, a22469, trivial⟩

theorem a22471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0561.g22471 ⟨trivial, trivial, trivial, trivial⟩

theorem a22472 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22472 ⟨trivial, a22471, trivial⟩

theorem a22473 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0561.g22473 ⟨trivial, trivial, a22472, trivial⟩

theorem a22474 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0561.g22474 ⟨trivial, trivial, trivial, a22473, trivial⟩

theorem a22475 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0561.g22475 ⟨trivial, trivial, trivial, trivial⟩

theorem a22476 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0561.g22476 ⟨trivial, a22475, trivial⟩

theorem a22477 : GoodAt (mkPar 12 5) tab12 [9, 5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0561.g22477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22478 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 254 Block0561.g22478 ⟨a22477, a22476, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a22474, trivial⟩

theorem a22479 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0561.g22479 ⟨a22478, a22470, a22467, trivial, trivial, a22465, trivial⟩

theorem a22480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0562.g22480 ⟨a22479, trivial, trivial⟩

theorem a22481 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22481 ⟨trivial, a22480, trivial⟩

theorem a22482 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0562.g22482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22483 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0562.g22483 ⟨a22482, trivial, trivial, trivial⟩

theorem a22484 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0562.g22484 ⟨trivial, trivial, trivial, trivial⟩

theorem a22485 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0562.g22485 ⟨trivial, trivial, a22484, trivial⟩

theorem a22486 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0562.g22486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0562.g22487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0562.g22488 ⟨a22487, trivial, trivial⟩

theorem a22489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22489 ⟨trivial, a22488, trivial⟩

theorem a22490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22490 ⟨trivial, a22489, trivial⟩

theorem a22491 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22491 ⟨trivial, a22490, trivial⟩

theorem a22492 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22492 ⟨trivial, a22491, trivial⟩

theorem a22493 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0562.g22493 ⟨trivial, trivial, trivial, trivial⟩

theorem a22494 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22494 ⟨trivial, a22493, trivial⟩

theorem a22495 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0562.g22495 ⟨trivial, a22494, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22496 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0562.g22496 ⟨a22495, a22492, trivial, trivial⟩

theorem a22497 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22497 ⟨trivial, a22496, trivial⟩

theorem a22498 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 11 2047 Block0562.g22498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22499 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0562.g22499 ⟨a22498, a22497, trivial, a22486, a22485, trivial, trivial, a22483, trivial⟩

theorem a22500 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0562.g22500 ⟨a22499, a22481, trivial, trivial⟩

theorem a22501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0562.g22501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22502 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0562.g22502 ⟨a22501, trivial, trivial⟩

theorem a22503 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22503 ⟨trivial, a22502, trivial⟩

theorem a22504 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0562.g22504 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22505 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0562.g22505 ⟨a22504, a22503, trivial⟩

theorem a22506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0562.g22506 ⟨trivial, trivial, a22505, trivial⟩

theorem a22507 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0562.g22507 ⟨trivial, trivial, trivial, trivial⟩

theorem a22508 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22508 ⟨trivial, a22507, trivial⟩

theorem a22509 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0562.g22509 ⟨trivial, trivial, trivial⟩

theorem a22510 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22510 ⟨trivial, a22509, trivial⟩

theorem a22511 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22511 ⟨trivial, a22510, trivial⟩

theorem a22512 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0562.g22512 ⟨trivial, trivial, trivial, trivial⟩

theorem a22513 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0562.g22513 ⟨trivial, trivial, trivial, a22512, trivial⟩

theorem a22514 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0562.g22514 ⟨trivial, trivial, trivial, trivial⟩

theorem a22515 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0562.g22515 ⟨trivial, a22514, trivial⟩

theorem a22516 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0562.g22516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22517 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0562.g22517 ⟨a22516, a22515, trivial, trivial, trivial, trivial, trivial, trivial, a22513, trivial⟩

theorem a22518 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0562.g22518 ⟨a22517, a22511, a22508, trivial, trivial, a22506, trivial⟩

theorem a22519 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0562.g22519 ⟨a22518, trivial, trivial⟩

theorem a22520 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22520 ⟨trivial, a22519, trivial⟩

theorem a22521 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0563.g22521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22522 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0563.g22522 ⟨a22521, trivial, trivial, trivial⟩

theorem a22523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0563.g22523 ⟨trivial, trivial, trivial⟩

theorem a22524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22524 ⟨trivial, a22523, trivial⟩

theorem a22525 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22525 ⟨trivial, a22524, trivial⟩

theorem a22526 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0563.g22526 ⟨trivial, trivial, trivial, trivial⟩

theorem a22527 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22527 ⟨trivial, a22526, trivial⟩

theorem a22528 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0563.g22528 ⟨trivial, a22527, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22529 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0563.g22529 ⟨a22528, a22525, trivial, trivial⟩

theorem a22530 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22530 ⟨trivial, a22529, trivial⟩

theorem a22531 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0563.g22531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22532 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0563.g22532 ⟨a22531, a22530, trivial, trivial, trivial, trivial, a22522, trivial⟩

theorem a22533 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0563.g22533 ⟨a22532, a22520, trivial, trivial⟩

theorem a22534 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22534 ⟨trivial, a22533, trivial⟩

theorem a22535 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0563.g22535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22536 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0563.g22536 ⟨a22535, trivial, trivial, trivial⟩

theorem a22537 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22537 ⟨trivial, a22536, trivial⟩

theorem a22538 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0563.g22538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22539 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0563.g22539 ⟨a22538, a22537, trivial, trivial, trivial⟩

theorem a22540 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0563.g22540 ⟨trivial, trivial, trivial⟩

theorem a22541 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0563.g22541 ⟨trivial, a22540, trivial, trivial, trivial⟩

theorem a22542 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22542 ⟨trivial, a22541, trivial⟩

theorem a22543 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0563.g22543 ⟨trivial, a22542, trivial, trivial⟩

theorem a22544 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0563.g22544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22545 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0563.g22545 ⟨a22544, trivial, trivial, trivial⟩

theorem a22546 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22546 ⟨trivial, a22545, trivial⟩

theorem a22547 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0563.g22547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22548 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0563.g22548 ⟨a22547, a22546, trivial, trivial, trivial⟩

theorem a22549 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22549 ⟨trivial, a22548, trivial⟩

theorem a22550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0563.g22550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22551 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0563.g22551 ⟨a22550, trivial⟩

theorem a22552 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0563.g22552 ⟨trivial, a22551, trivial, trivial⟩

theorem a22553 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22553 ⟨trivial, a22552, trivial⟩

theorem a22554 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0563.g22554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22555 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22555 ⟨trivial, a22554, trivial⟩

theorem a22556 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0563.g22556 ⟨trivial, a22555, trivial, trivial, trivial, trivial⟩

theorem a22557 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0563.g22557 ⟨trivial, a22556, trivial⟩

theorem a22558 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 367 Block0563.g22558 ⟨trivial, a22557, trivial, trivial, a22553, trivial, trivial, trivial, trivial, trivial⟩

theorem a22559 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0563.g22559 ⟨a22558, a22549, trivial, a22543, trivial, trivial, trivial, a22539, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
