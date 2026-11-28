module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0760
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0761
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0762
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0763
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0189

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a30400 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0760.g30400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a30399, trivial⟩

theorem a30401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0760.g30401 ⟨a30400, a30398, trivial⟩

theorem a30402 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30402 ⟨trivial, a30401, trivial⟩

theorem a30403 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0760.g30403 ⟨trivial, trivial, trivial, trivial⟩

theorem a30404 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30404 ⟨trivial, a30403, trivial⟩

theorem a30405 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0760.g30405 ⟨trivial, a30404, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30406 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0760.g30406 ⟨a30405, a30402, trivial, trivial⟩

theorem a30407 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30407 ⟨trivial, a30406, trivial⟩

theorem a30408 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0760.g30408 ⟨trivial, a30407, a30396, trivial⟩

theorem a30409 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0760.g30409 ⟨trivial, trivial, trivial⟩

theorem a30410 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30410 ⟨trivial, a30409, trivial⟩

theorem a30411 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0760.g30411 ⟨trivial, a30410, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30412 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0760.g30412 ⟨a30411, trivial, trivial⟩

theorem a30413 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30413 ⟨trivial, a30412, trivial⟩

theorem a30414 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0760.g30414 ⟨trivial, trivial, trivial, trivial⟩

theorem a30415 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0760.g30415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0760.g30416 ⟨trivial, trivial, trivial, trivial⟩

theorem a30417 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30417 ⟨trivial, a30416, trivial⟩

theorem a30418 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0760.g30418 ⟨trivial, a30417, trivial, trivial, trivial⟩

theorem a30419 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30419 ⟨trivial, a30418, trivial⟩

theorem a30420 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0760.g30420 ⟨trivial, a30419, trivial, trivial⟩

theorem a30421 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0760.g30421 ⟨trivial, trivial, trivial, trivial⟩

theorem a30422 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30422 ⟨trivial, a30421, trivial⟩

theorem a30423 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0760.g30423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30424 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0760.g30424 ⟨a30423, a30422, a30420, a30415, trivial, trivial, a30414, trivial⟩

theorem a30425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0760.g30425 ⟨a30424, a30413, a30408, trivial, trivial, a30392, trivial⟩

theorem a30426 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0760.g30426 ⟨a30425, a30386, trivial⟩

theorem a30427 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0760.g30427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0760.g30428 ⟨a30427, trivial, trivial⟩

theorem a30429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0760.g30429 ⟨trivial, trivial, trivial⟩

theorem a30430 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0760.g30430 ⟨trivial, a30429, trivial, trivial⟩

theorem a30431 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30431 ⟨trivial, a30430, trivial⟩

theorem a30432 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0760.g30432 ⟨trivial, a30431, trivial⟩

theorem a30433 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0760.g30433 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30434 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0760.g30434 ⟨a30433, trivial, trivial⟩

theorem a30435 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0760.g30435 ⟨a30434, trivial⟩

theorem a30436 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0760.g30436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30437 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0760.g30437 ⟨a30436, a30435, a30432, trivial, trivial, a30428, trivial⟩

theorem a30438 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0760.g30438 ⟨a30437, trivial, trivial⟩

theorem a30439 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0760.g30439 ⟨trivial, trivial, trivial, trivial⟩

theorem a30440 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0761.g30440 ⟨trivial, trivial, trivial, trivial, a30439, trivial⟩

theorem a30441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0761.g30441 ⟨a30440, a30438, trivial⟩

theorem a30442 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0761.g30442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30443 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0761.g30443 ⟨a30442, trivial, trivial, trivial⟩

theorem a30444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0761.g30444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30445 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0761.g30445 ⟨trivial, trivial, trivial, trivial⟩

theorem a30446 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30446 ⟨trivial, a30445, trivial⟩

theorem a30447 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0761.g30447 ⟨trivial, a30446, trivial, trivial, trivial, trivial, a30444, trivial⟩

theorem a30448 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0761.g30448 ⟨a30447, a30443, trivial⟩

theorem a30449 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0761.g30449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30450 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0761.g30450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0761.g30451 ⟨a30450, trivial, trivial, trivial, trivial⟩

theorem a30452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30452 ⟨trivial, a30451, trivial⟩

theorem a30453 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0761.g30453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30454 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0761.g30454 ⟨a30453, a30452, a30449, trivial⟩

theorem a30455 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30455 ⟨trivial, a30454, trivial⟩

theorem a30456 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30456 ⟨trivial, a30455, trivial⟩

theorem a30457 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0761.g30457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30458 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0761.g30458 ⟨a30457, trivial, trivial, trivial⟩

theorem a30459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0761.g30459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30460 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0761.g30460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30461 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30461 ⟨trivial, a30460, trivial⟩

theorem a30462 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0761.g30462 ⟨trivial, a30461, trivial, trivial, trivial, trivial, a30459, trivial⟩

theorem a30463 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0761.g30463 ⟨a30462, a30458, trivial⟩

theorem a30464 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30464 ⟨trivial, a30463, trivial⟩

theorem a30465 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0761.g30465 ⟨trivial, trivial, trivial, trivial⟩

theorem a30466 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0761.g30466 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30467 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30467 ⟨trivial, a30466, trivial⟩

theorem a30468 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30468 ⟨trivial, a30467, trivial⟩

theorem a30469 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0761.g30469 ⟨trivial, trivial, trivial, trivial⟩

theorem a30470 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30470 ⟨trivial, a30469, trivial⟩

theorem a30471 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0761.g30471 ⟨trivial, a30470, a30468, trivial, trivial, trivial, a30465, trivial⟩

theorem a30472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0761.g30472 ⟨a30471, a30464, a30456, trivial, trivial, a30448, trivial⟩

theorem a30473 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0761.g30473 ⟨a30472, trivial, trivial⟩

theorem a30474 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0761.g30474 ⟨trivial, trivial, trivial, trivial⟩

theorem a30475 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0761.g30475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0761.g30476 ⟨a30475, a30474, trivial⟩

theorem a30477 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30477 ⟨trivial, a30476, trivial⟩

theorem a30478 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0761.g30478 ⟨trivial, trivial, trivial, trivial⟩

theorem a30479 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0761.g30479 ⟨trivial, a30478, trivial⟩

theorem a30480 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0762.g30480 ⟨trivial, a30479, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0762.g30481 ⟨a30480, a30477, trivial, trivial⟩

theorem a30482 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0762.g30482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0762.g30483 ⟨a30482, trivial, trivial⟩

theorem a30484 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30484 ⟨trivial, a30483, trivial⟩

theorem a30485 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0762.g30485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30486 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0762.g30486 ⟨a30485, a30484, trivial, trivial⟩

theorem a30487 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30487 ⟨trivial, a30486, trivial⟩

theorem a30488 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0762.g30488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30489 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0762.g30489 ⟨trivial, trivial, trivial⟩

theorem a30490 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0762.g30490 ⟨trivial, trivial, a30489, trivial, trivial, trivial, a30488, trivial⟩

theorem a30491 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0762.g30491 ⟨a30490, a30487, trivial, trivial, a30481, trivial⟩

theorem a30492 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0762.g30492 ⟨a30491, a30473, trivial⟩

theorem a30493 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0762.g30493 ⟨trivial, trivial, trivial⟩

theorem a30494 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30494 ⟨trivial, a30493, trivial⟩

theorem a30495 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0762.g30495 ⟨a30494, a30492, trivial⟩

theorem a30496 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0762.g30496 ⟨trivial, trivial, trivial⟩

theorem a30497 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0762.g30497 ⟨trivial, trivial, trivial⟩

theorem a30498 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30498 ⟨trivial, a30497, trivial⟩

theorem a30499 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0762.g30499 ⟨trivial, a30498, a30496, trivial⟩

theorem a30500 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0762.g30500 ⟨a30499, a30495, a30441, trivial⟩

theorem a30501 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0762.g30501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0762.g30502 ⟨a30501, trivial, trivial, trivial⟩

theorem a30503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30503 ⟨trivial, a30502, trivial⟩

theorem a30504 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0762.g30504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30505 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0762.g30505 ⟨a30504, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0762.g30506 ⟨a30505, a30503, trivial, trivial⟩

theorem a30507 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0762.g30507 ⟨trivial, trivial, trivial⟩

theorem a30508 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0762.g30508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0762.g30509 ⟨a30508, trivial, a30507, trivial, trivial⟩

theorem a30510 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0762.g30510 ⟨trivial, trivial, trivial, trivial⟩

theorem a30511 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0762.g30511 ⟨trivial, trivial, trivial, trivial⟩

theorem a30512 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30512 ⟨trivial, a30511, trivial⟩

theorem a30513 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0762.g30513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30514 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0762.g30514 ⟨a30513, a30512, a30510, trivial, trivial, trivial, a30509, trivial⟩

theorem a30515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0762.g30515 ⟨a30514, a30506, trivial⟩

theorem a30516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0762.g30516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30517 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0762.g30517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30518 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0762.g30518 ⟨a30517, trivial, trivial, trivial, trivial⟩

theorem a30519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0762.g30519 ⟨trivial, a30518, trivial⟩

theorem a30520 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0763.g30520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30521 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0763.g30521 ⟨a30520, a30519, a30516, trivial⟩

theorem a30522 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0763.g30522 ⟨trivial, trivial, trivial, trivial⟩

theorem a30523 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0763.g30523 ⟨a30522, trivial, a30521, trivial⟩

theorem a30524 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30525 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0763.g30525 ⟨a30524, trivial, a30523, trivial⟩

theorem a30526 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0763.g30526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30527 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0763.g30527 ⟨a30526, trivial, trivial, trivial⟩

theorem a30528 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0763.g30528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30529 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0763.g30529 ⟨a30528, a30527, trivial⟩

theorem a30530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0763.g30530 ⟨trivial, trivial, trivial, trivial⟩

theorem a30531 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30531 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30532 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0763.g30532 ⟨trivial, a30531, trivial⟩

theorem a30533 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0763.g30533 ⟨trivial, a30532, trivial, trivial, trivial, trivial, a30530, trivial⟩

theorem a30534 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0763.g30534 ⟨a30533, trivial, trivial, trivial⟩

theorem a30535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30536 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30537 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0763.g30537 ⟨trivial, a30536, trivial⟩

theorem a30538 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0763.g30538 ⟨trivial, a30537, trivial, trivial, trivial, trivial, a30535, trivial⟩

theorem a30539 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0763.g30539 ⟨a30538, a30534, trivial⟩

theorem a30540 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0763.g30540 ⟨trivial, a30539, trivial⟩

theorem a30541 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0763.g30541 ⟨trivial, a30540, a30529, trivial⟩

theorem a30542 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0763.g30542 ⟨trivial, trivial, trivial, trivial⟩

theorem a30543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0763.g30543 ⟨trivial, trivial, trivial, trivial⟩

theorem a30544 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0763.g30544 ⟨trivial, a30543, trivial⟩

theorem a30545 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0763.g30545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30546 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0763.g30546 ⟨a30545, a30544, a30542, trivial⟩

theorem a30547 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0763.g30547 ⟨trivial, trivial, trivial, trivial⟩

theorem a30548 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30549 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0763.g30549 ⟨trivial, trivial, a30548, trivial⟩

theorem a30550 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0763.g30550 ⟨trivial, trivial, a30549, trivial⟩

theorem a30551 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0763.g30551 ⟨trivial, trivial, trivial, trivial⟩

theorem a30552 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0763.g30553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30554 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0763.g30554 ⟨trivial, a30553, trivial⟩

theorem a30555 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0763.g30555 ⟨trivial, a30554, a30552, trivial⟩

theorem a30556 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0763.g30556 ⟨trivial, a30555, trivial⟩

theorem a30557 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0763.g30557 ⟨trivial, a30556, a30551, trivial⟩

theorem a30558 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0763.g30558 ⟨trivial, trivial, trivial⟩

theorem a30559 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0763.g30559 ⟨a30558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
