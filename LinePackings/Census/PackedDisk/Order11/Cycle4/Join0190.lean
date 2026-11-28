module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0760
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0761
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0762
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0763
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0189

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a30400 : GoodAt (mkPar 11 4) tab11 [2, 6, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30400 ⟨trivial, a30399, trivial⟩

theorem a30401 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0760.g30401 ⟨trivial, a30400, trivial, a30398, trivial⟩

theorem a30402 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0760.g30402 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30403 : GoodAt (mkPar 11 4) tab11 [0, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0760.g30403 ⟨a30402, trivial, trivial⟩

theorem a30404 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0760.g30404 ⟨trivial, trivial, trivial, trivial⟩

theorem a30405 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30405 ⟨trivial, a30404, trivial⟩

theorem a30406 : GoodAt (mkPar 11 4) tab11 [2, 0, 8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30406 ⟨trivial, a30405, trivial⟩

theorem a30407 : GoodAt (mkPar 11 4) tab11 [0, 8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0760.g30407 ⟨trivial, a30406, trivial, a30403, trivial⟩

theorem a30408 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30408 ⟨trivial, a30407, trivial⟩

theorem a30409 : GoodAt (mkPar 11 4) tab11 [9, 6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0760.g30409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30410 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 10 142 Block0760.g30410 ⟨a30409, a30408, trivial, a30401, a30397, a30392, trivial, trivial, trivial, a30391, trivial⟩

theorem a30411 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0760.g30411 ⟨a30410, a30386, a30363, a30347, a30338, trivial, a30337, trivial⟩

theorem a30412 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0760.g30412 ⟨a30411, a30319, a30304, trivial⟩

theorem a30413 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0760.g30413 ⟨trivial, trivial, trivial, trivial⟩

theorem a30414 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0760.g30414 ⟨trivial, trivial, trivial, trivial⟩

theorem a30415 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0760.g30415 ⟨a30414, trivial, trivial⟩

theorem a30416 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0760.g30416 ⟨trivial, trivial, trivial⟩

theorem a30417 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30417 ⟨trivial, a30416, trivial⟩

theorem a30418 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0760.g30418 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30419 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0760.g30419 ⟨a30418, a30417, a30415, trivial⟩

theorem a30420 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0760.g30420 ⟨trivial, trivial, trivial, trivial⟩

theorem a30421 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0760.g30421 ⟨a30420, trivial, a30419, trivial⟩

theorem a30422 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0760.g30422 ⟨trivial, trivial, trivial, trivial⟩

theorem a30423 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0760.g30423 ⟨a30422, trivial, trivial⟩

theorem a30424 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0760.g30424 ⟨trivial, trivial, trivial⟩

theorem a30425 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30425 ⟨trivial, a30424, trivial⟩

theorem a30426 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0760.g30426 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30427 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0760.g30427 ⟨a30426, a30425, a30423, trivial⟩

theorem a30428 : GoodAt (mkPar 11 4) tab11 [2, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30428 ⟨trivial, a30427, trivial⟩

theorem a30429 : GoodAt (mkPar 11 4) tab11 [3, 2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0760.g30429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30430 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0760.g30430 ⟨a30429, a30428, a30421, a30413, trivial⟩

theorem a30431 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0760.g30431 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30432 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0760.g30432 ⟨a30431, trivial⟩

theorem a30433 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0760.g30433 ⟨a30432, trivial⟩

theorem a30434 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0760.g30434 ⟨trivial, trivial, trivial⟩

theorem a30435 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30435 ⟨trivial, a30434, trivial⟩

theorem a30436 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0760.g30436 ⟨trivial, a30435, trivial⟩

theorem a30437 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0760.g30437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30438 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0760.g30438 ⟨a30437, a30436, trivial, trivial⟩

theorem a30439 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0760.g30439 ⟨a30438, a30433, trivial⟩

theorem a30440 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0761.g30440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30441 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0761.g30441 ⟨a30440, trivial, trivial⟩

theorem a30442 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0761.g30442 ⟨a30441, trivial⟩

theorem a30443 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0761.g30443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30444 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0761.g30444 ⟨a30443, trivial, trivial⟩

theorem a30445 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0761.g30445 ⟨a30444, a30442, trivial⟩

theorem a30446 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0761.g30446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30447 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0761.g30447 ⟨a30446, trivial, trivial, trivial, trivial⟩

theorem a30448 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0761.g30448 ⟨a30447, a30445, trivial⟩

theorem a30449 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30449 ⟨trivial, a30448, trivial⟩

theorem a30450 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0761.g30450 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30451 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0761.g30451 ⟨a30450, trivial, trivial⟩

theorem a30452 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0761.g30452 ⟨trivial, trivial, trivial, trivial⟩

theorem a30453 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30453 ⟨trivial, a30452, trivial⟩

theorem a30454 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0761.g30454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30455 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0761.g30455 ⟨a30454, a30453, trivial, trivial, trivial, a30451, trivial⟩

theorem a30456 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0761.g30456 ⟨a30455, a30449, a30439, trivial⟩

theorem a30457 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0761.g30457 ⟨trivial, trivial, trivial⟩

theorem a30458 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0761.g30458 ⟨trivial, trivial, trivial⟩

theorem a30459 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30459 ⟨trivial, a30458, trivial⟩

theorem a30460 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0761.g30460 ⟨trivial, a30459, trivial, a30457, trivial⟩

theorem a30461 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30461 ⟨trivial, a30460, trivial⟩

theorem a30462 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0761.g30462 ⟨a30461, trivial⟩

theorem a30463 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0761.g30463 ⟨trivial, trivial, trivial⟩

theorem a30464 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30464 ⟨trivial, a30463, trivial⟩

theorem a30465 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0761.g30465 ⟨trivial, a30464, trivial, trivial, trivial⟩

theorem a30466 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0761.g30466 ⟨trivial, trivial, trivial⟩

theorem a30467 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30467 ⟨trivial, a30466, trivial⟩

theorem a30468 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0761.g30468 ⟨trivial, a30467, trivial, trivial, trivial⟩

theorem a30469 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30469 ⟨trivial, a30468, trivial⟩

theorem a30470 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0761.g30470 ⟨trivial, a30469, a30465, trivial⟩

theorem a30471 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0761.g30471 ⟨a30470, a30462, a30456, trivial⟩

theorem a30472 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0761.g30472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30473 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0761.g30473 ⟨trivial, trivial, a30472, trivial⟩

theorem a30474 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0761.g30474 ⟨trivial, trivial, trivial⟩

theorem a30475 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0761.g30475 ⟨trivial, trivial, a30474, trivial⟩

theorem a30476 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0761.g30476 ⟨trivial, trivial, trivial, trivial⟩

theorem a30477 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0761.g30477 ⟨trivial, a30476, trivial⟩

theorem a30478 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0761.g30478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30479 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0761.g30479 ⟨a30478, a30477, trivial, trivial⟩

theorem a30480 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30480 ⟨trivial, a30479, trivial⟩

theorem a30481 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0762.g30481 ⟨trivial, a30480, a30475, trivial⟩

theorem a30482 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0762.g30482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30483 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30483 ⟨trivial, a30482, trivial⟩

theorem a30484 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0762.g30484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30485 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0762.g30485 ⟨a30484, trivial⟩

theorem a30486 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0762.g30486 ⟨trivial, a30485, trivial, trivial, trivial⟩

theorem a30487 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0762.g30487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30488 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0762.g30488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30489 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30489 ⟨trivial, a30488, trivial⟩

theorem a30490 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0762.g30490 ⟨trivial, a30489, a30487, trivial⟩

theorem a30491 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30491 ⟨trivial, a30490, trivial⟩

theorem a30492 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0762.g30492 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30493 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0762.g30493 ⟨a30492, a30491, trivial, a30486, trivial, a30483, trivial⟩

theorem a30494 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0762.g30494 ⟨a30493, a30481, a30473, trivial⟩

theorem a30495 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0762.g30495 ⟨a30494, trivial⟩

theorem a30496 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0762.g30496 ⟨trivial, trivial, trivial, trivial⟩

theorem a30497 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0762.g30497 ⟨trivial, trivial, a30496, trivial⟩

theorem a30498 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0762.g30498 ⟨trivial, trivial, trivial⟩

theorem a30499 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30499 ⟨trivial, a30498, trivial⟩

theorem a30500 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0762.g30500 ⟨trivial, a30499, trivial, trivial⟩

theorem a30501 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30501 ⟨trivial, a30500, trivial⟩

theorem a30502 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0762.g30502 ⟨trivial, a30501, a30497, trivial, trivial⟩

theorem a30503 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0762.g30503 ⟨trivial, trivial, trivial⟩

theorem a30504 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30504 ⟨trivial, a30503, trivial⟩

theorem a30505 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0762.g30505 ⟨trivial, trivial, a30504, trivial⟩

theorem a30506 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0762.g30506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30507 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0762.g30507 ⟨a30506, trivial, trivial, trivial⟩

theorem a30508 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0762.g30508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30509 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30509 ⟨trivial, a30508, trivial⟩

theorem a30510 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0762.g30510 ⟨trivial, a30509, trivial, trivial, trivial, trivial⟩

theorem a30511 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0762.g30511 ⟨a30510, a30507, trivial⟩

theorem a30512 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0762.g30512 ⟨trivial, trivial, trivial⟩

theorem a30513 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0762.g30513 ⟨trivial, trivial, trivial, trivial⟩

theorem a30514 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30514 ⟨trivial, a30513, trivial⟩

theorem a30515 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0762.g30515 ⟨trivial, a30514, trivial, trivial, trivial, a30512, trivial⟩

theorem a30516 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0762.g30516 ⟨a30515, a30511, trivial⟩

theorem a30517 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0762.g30517 ⟨trivial, a30516, trivial⟩

theorem a30518 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0762.g30518 ⟨trivial, trivial, trivial⟩

theorem a30519 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0762.g30519 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30520 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30520 ⟨trivial, a30519, trivial⟩

theorem a30521 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30521 ⟨trivial, a30520, trivial⟩

theorem a30522 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0763.g30522 ⟨trivial, a30521, a30518, trivial⟩

theorem a30523 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0763.g30523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30524 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30524 ⟨trivial, a30523, trivial⟩

theorem a30525 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0763.g30525 ⟨trivial, a30524, trivial, trivial, trivial⟩

theorem a30526 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0763.g30526 ⟨trivial, trivial, trivial⟩

theorem a30527 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0763.g30527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30528 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30528 ⟨trivial, a30527, trivial⟩

theorem a30529 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30529 ⟨trivial, a30528, trivial⟩

theorem a30530 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0763.g30530 ⟨trivial, a30529, a30526, trivial⟩

theorem a30531 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30531 ⟨trivial, a30530, trivial⟩

theorem a30532 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0763.g30532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30533 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0763.g30533 ⟨a30532, a30531, trivial, a30525, trivial, trivial, a30522, trivial⟩

theorem a30534 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0763.g30534 ⟨a30533, a30517, a30505, a30502, trivial, trivial⟩

theorem a30535 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0763.g30535 ⟨a30534, a30495, trivial⟩

theorem a30536 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0763.g30536 ⟨trivial, trivial, trivial⟩

theorem a30537 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30537 ⟨trivial, a30536, trivial⟩

theorem a30538 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0763.g30538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30539 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0763.g30539 ⟨a30538, trivial, trivial⟩

theorem a30540 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30540 ⟨trivial, a30539, trivial⟩

theorem a30541 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0763.g30541 ⟨trivial, trivial, a30540, trivial⟩

theorem a30542 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0763.g30542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30543 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0763.g30543 ⟨a30542, trivial, trivial⟩

theorem a30544 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30544 ⟨trivial, a30543, trivial⟩

theorem a30545 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30545 ⟨trivial, a30544, trivial⟩

theorem a30546 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0763.g30546 ⟨trivial, a30545, a30541, a30537, trivial⟩

theorem a30547 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0763.g30547 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30548 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0763.g30548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30549 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0763.g30549 ⟨a30548, trivial⟩

theorem a30550 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30550 ⟨trivial, a30549, trivial⟩

theorem a30551 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0763.g30551 ⟨trivial, trivial, trivial, trivial⟩

theorem a30552 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30552 ⟨trivial, a30551, trivial⟩

theorem a30553 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0763.g30553 ⟨trivial, a30552, a30550, trivial, trivial⟩

theorem a30554 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0763.g30554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30555 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0763.g30555 ⟨a30554, trivial⟩

theorem a30556 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30556 ⟨trivial, a30555, trivial⟩

theorem a30557 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0763.g30557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30558 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0763.g30558 ⟨trivial, a30557, trivial⟩

theorem a30559 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0763.g30559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
