module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0560
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0561
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0562
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0563
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0138
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0139

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a22400 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22400 ⟨trivial, trivial, trivial, trivial⟩

theorem a22401 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22401 ⟨trivial, a22400, trivial⟩

theorem a22402 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0560.g22402 ⟨trivial, a22401, trivial, trivial, trivial, trivial⟩

theorem a22403 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0560.g22403 ⟨a22402, a22399, trivial⟩

theorem a22404 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22404 ⟨trivial, a22403, trivial⟩

theorem a22405 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0560.g22405 ⟨trivial, trivial, trivial⟩

theorem a22406 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22406 ⟨trivial, a22405, trivial⟩

theorem a22407 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0560.g22407 ⟨trivial, trivial, trivial⟩

theorem a22408 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0560.g22408 ⟨trivial, trivial, trivial⟩

theorem a22409 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22409 ⟨trivial, a22408, trivial⟩

theorem a22410 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0560.g22410 ⟨trivial, a22409, a22407, trivial⟩

theorem a22411 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22411 ⟨trivial, a22410, trivial⟩

theorem a22412 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0560.g22412 ⟨trivial, a22411, trivial, trivial, trivial, a22406, trivial⟩

theorem a22413 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0560.g22413 ⟨a22412, a22404, trivial, a22388, trivial⟩

theorem a22414 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22414 ⟨trivial, a22413, trivial⟩

theorem a22415 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0560.g22415 ⟨trivial, trivial, trivial⟩

theorem a22416 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22416 ⟨trivial, a22415, trivial⟩

theorem a22417 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0560.g22417 ⟨trivial, trivial, a22416, trivial⟩

theorem a22418 : GoodAt (mkPar 11 4) tab11 [2, 0, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22418 ⟨trivial, a22417, trivial⟩

theorem a22419 : GoodAt (mkPar 11 4) tab11 [0, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0560.g22419 ⟨trivial, a22418, trivial, trivial, trivial⟩

theorem a22420 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22421 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22422 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0560.g22422 ⟨a22421, trivial⟩

theorem a22423 : GoodAt (mkPar 11 4) tab11 [0, 4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0560.g22423 ⟨trivial, a22422, trivial, a22420, trivial⟩

theorem a22424 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22425 : GoodAt (mkPar 11 4) tab11 [2, 4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22425 ⟨trivial, a22424, trivial⟩

theorem a22426 : GoodAt (mkPar 11 4) tab11 [4, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0560.g22426 ⟨trivial, a22425, trivial, a22423, trivial⟩

theorem a22427 : GoodAt (mkPar 11 4) tab11 [0, 5, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0560.g22427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22428 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 5, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22428 ⟨trivial, trivial, trivial, trivial⟩

theorem a22429 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 5, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22429 ⟨trivial, a22428, trivial⟩

theorem a22430 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0560.g22430 ⟨trivial, a22429, trivial, trivial, trivial⟩

theorem a22431 : GoodAt (mkPar 11 4) tab11 [2, 5, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22431 ⟨trivial, a22430, trivial⟩

theorem a22432 : GoodAt (mkPar 11 4) tab11 [5, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0560.g22432 ⟨trivial, a22431, trivial, a22427, trivial⟩

theorem a22433 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22433 ⟨trivial, trivial, trivial, trivial⟩

theorem a22434 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0560.g22434 ⟨trivial, trivial, trivial, trivial⟩

theorem a22435 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0560.g22435 ⟨trivial, trivial, a22434, trivial⟩

theorem a22436 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22436 ⟨trivial, a22435, trivial⟩

theorem a22437 : GoodAt (mkPar 11 4) tab11 [0, 7, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0560.g22437 ⟨trivial, a22436, trivial, trivial, a22433, trivial⟩

theorem a22438 : GoodAt (mkPar 11 4) tab11 [7, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0560.g22438 ⟨trivial, a22437, trivial⟩

theorem a22439 : GoodAt (mkPar 11 4) tab11 [0, 7, 8, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0560.g22439 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22440 : GoodAt (mkPar 11 4) tab11 [7, 8, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0561.g22440 ⟨a22439, trivial⟩

theorem a22441 : GoodAt (mkPar 11 4) tab11 [8, 8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 127 Block0561.g22441 ⟨a22440, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22442 : GoodAt (mkPar 11 4) tab11 [8, 5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 9 78 Block0561.g22442 ⟨a22441, a22438, trivial, a22432, a22426, trivial, trivial, trivial, a22419, trivial⟩

theorem a22443 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 9 78 Block0561.g22443 ⟨a22442, a22414, trivial, a22375, a22360, trivial, trivial, trivial, a22349, trivial⟩

theorem a22444 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0561.g22444 ⟨a22443, a22330, a22240, a22213, trivial, a22201, trivial⟩

theorem a22445 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0561.g22445 ⟨a22444, a22144, trivial⟩

theorem a22446 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0561.g22446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22447 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0561.g22447 ⟨a22446, trivial, trivial⟩

theorem a22448 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22448 ⟨trivial, a22447, trivial⟩

theorem a22449 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0561.g22449 ⟨trivial, a22448, trivial, trivial⟩

theorem a22450 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22450 ⟨trivial, a22449, trivial⟩

theorem a22451 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22452 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0561.g22452 ⟨a22451, trivial⟩

theorem a22453 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0561.g22453 ⟨trivial, a22452, trivial, trivial, trivial⟩

theorem a22454 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0561.g22454 ⟨a22453, a22450, trivial, trivial, trivial⟩

theorem a22455 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0561.g22455 ⟨a22454, trivial⟩

theorem a22456 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0561.g22456 ⟨a22455, trivial⟩

theorem a22457 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22457 ⟨trivial, trivial, trivial, trivial⟩

theorem a22458 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0561.g22458 ⟨a22457, trivial, trivial⟩

theorem a22459 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22460 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0561.g22460 ⟨a22459, a22458, trivial⟩

theorem a22461 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22461 ⟨trivial, a22460, trivial⟩

theorem a22462 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22462 ⟨trivial, trivial, trivial, trivial⟩

theorem a22463 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22463 ⟨trivial, trivial, trivial, trivial⟩

theorem a22464 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22464 ⟨trivial, a22463, trivial⟩

theorem a22465 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0561.g22465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22466 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0561.g22466 ⟨a22465, a22464, trivial, trivial, a22462, trivial⟩

theorem a22467 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0561.g22467 ⟨a22466, a22461, trivial, trivial⟩

theorem a22468 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0561.g22468 ⟨a22467, a22456, trivial⟩

theorem a22469 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22469 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22470 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0561.g22470 ⟨a22469, trivial⟩

theorem a22471 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0561.g22471 ⟨a22470, trivial⟩

theorem a22472 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22472 ⟨trivial, trivial, trivial, trivial⟩

theorem a22473 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 1, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0561.g22473 ⟨trivial, trivial, trivial, trivial⟩

theorem a22474 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0561.g22474 ⟨trivial, a22473, trivial⟩

theorem a22475 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0561.g22475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22476 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0561.g22476 ⟨a22475, a22474, trivial, trivial, a22472, trivial⟩

theorem a22477 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0561.g22477 ⟨a22476, trivial, trivial⟩

theorem a22478 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0561.g22478 ⟨a22477, a22471, trivial⟩

theorem a22479 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0561.g22479 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22480 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0562.g22480 ⟨a22479, trivial, trivial⟩

theorem a22481 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22481 ⟨trivial, trivial, trivial, trivial⟩

theorem a22482 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22482 ⟨trivial, a22481, trivial⟩

theorem a22483 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0562.g22483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22484 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0562.g22484 ⟨a22483, a22482, trivial, trivial, trivial, trivial, trivial⟩

theorem a22485 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0562.g22485 ⟨a22484, trivial, a22480, trivial⟩

theorem a22486 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0562.g22486 ⟨a22485, a22478, trivial⟩

theorem a22487 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22487 ⟨trivial, a22486, trivial⟩

theorem a22488 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0562.g22488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22489 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0562.g22489 ⟨a22488, trivial, trivial, trivial⟩

theorem a22490 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0562.g22490 ⟨a22489, trivial, trivial⟩

theorem a22491 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0562.g22491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22492 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0562.g22492 ⟨a22491, trivial, trivial, trivial, trivial, trivial⟩

theorem a22493 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0562.g22493 ⟨a22492, a22490, trivial⟩

theorem a22494 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0562.g22494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22495 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0562.g22495 ⟨a22494, trivial, trivial, trivial⟩

theorem a22496 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0562.g22496 ⟨a22495, trivial, trivial⟩

theorem a22497 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0562.g22497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22498 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0562.g22498 ⟨a22497, trivial, trivial⟩

theorem a22499 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22499 ⟨trivial, a22498, trivial⟩

theorem a22500 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22501 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0562.g22501 ⟨a22500, a22499, a22496, trivial⟩

theorem a22502 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22502 ⟨trivial, a22501, trivial⟩

theorem a22503 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22503 ⟨trivial, trivial, trivial, trivial⟩

theorem a22504 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0562.g22504 ⟨trivial, trivial, trivial⟩

theorem a22505 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0562.g22505 ⟨trivial, trivial, trivial⟩

theorem a22506 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22506 ⟨trivial, a22505, trivial⟩

theorem a22507 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0562.g22507 ⟨trivial, a22506, trivial, a22504, trivial⟩

theorem a22508 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22508 ⟨trivial, a22507, trivial⟩

theorem a22509 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22510 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22510 ⟨trivial, a22509, trivial⟩

theorem a22511 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0562.g22511 ⟨trivial, a22510, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22512 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0562.g22512 ⟨a22511, a22508, trivial, trivial, trivial, trivial, a22503, trivial⟩

theorem a22513 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0562.g22513 ⟨a22512, a22502, trivial, trivial, a22493, trivial⟩

theorem a22514 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0562.g22514 ⟨a22513, a22487, a22468, trivial⟩

theorem a22515 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0562.g22515 ⟨trivial, trivial, trivial, trivial⟩

theorem a22516 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0562.g22516 ⟨a22515, trivial, trivial⟩

theorem a22517 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0562.g22517 ⟨trivial, trivial, trivial⟩

theorem a22518 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0562.g22518 ⟨trivial, a22517, trivial⟩

theorem a22519 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0562.g22519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22520 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0563.g22520 ⟨a22519, a22518, a22516, trivial⟩

theorem a22521 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22521 ⟨trivial, a22520, trivial⟩

theorem a22522 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0563.g22522 ⟨a22521, trivial⟩

theorem a22523 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0563.g22523 ⟨trivial, trivial, trivial, trivial⟩

theorem a22524 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0563.g22524 ⟨a22523, trivial, trivial⟩

theorem a22525 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0563.g22525 ⟨trivial, trivial, trivial⟩

theorem a22526 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22526 ⟨trivial, a22525, trivial⟩

theorem a22527 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0563.g22527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22528 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0563.g22528 ⟨a22527, a22526, a22524, trivial⟩

theorem a22529 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0563.g22529 ⟨trivial, trivial, trivial, trivial⟩

theorem a22530 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0563.g22530 ⟨a22529, trivial, trivial⟩

theorem a22531 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0563.g22531 ⟨trivial, trivial, trivial⟩

theorem a22532 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22532 ⟨trivial, a22531, trivial⟩

theorem a22533 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0563.g22533 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22534 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0563.g22534 ⟨a22533, a22532, a22530, trivial⟩

theorem a22535 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22535 ⟨trivial, a22534, trivial⟩

theorem a22536 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0563.g22536 ⟨trivial, a22535, a22528, trivial⟩

theorem a22537 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0563.g22537 ⟨a22536, a22522, a22514, trivial⟩

theorem a22538 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0563.g22538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22539 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0563.g22539 ⟨trivial, trivial, trivial, a22538, trivial⟩

theorem a22540 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22540 ⟨trivial, a22539, trivial⟩

theorem a22541 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0563.g22541 ⟨trivial, a22540, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22542 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0563.g22542 ⟨a22541, trivial, trivial, trivial⟩

theorem a22543 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22543 ⟨trivial, a22542, trivial⟩

theorem a22544 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0563.g22544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22545 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0563.g22545 ⟨a22544, trivial⟩

theorem a22546 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0563.g22546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22547 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0563.g22547 ⟨a22546, trivial, trivial, trivial, trivial⟩

theorem a22548 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22548 ⟨trivial, a22547, trivial⟩

theorem a22549 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0563.g22549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22550 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0563.g22550 ⟨a22549, a22548, trivial, trivial, trivial⟩

theorem a22551 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0563.g22551 ⟨a22550, trivial⟩

theorem a22552 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0563.g22552 ⟨trivial, a22551, a22545, trivial⟩

theorem a22553 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0563.g22553 ⟨trivial, trivial, trivial⟩

theorem a22554 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0563.g22554 ⟨trivial, trivial, a22553, trivial⟩

theorem a22555 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0563.g22555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22556 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0563.g22556 ⟨trivial, trivial, trivial, trivial, a22555, trivial⟩

theorem a22557 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0563.g22557 ⟨trivial, a22556, trivial⟩

theorem a22558 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0563.g22558 ⟨trivial, a22557, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22559 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0563.g22559 ⟨a22558, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
