module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0660
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0661
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0662
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0663
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0164

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a26400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0660.g26400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26401 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0660.g26401 ⟨trivial, trivial, trivial, a26400, trivial⟩

theorem a26402 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0660.g26402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26403 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26403 ⟨trivial, a26402, trivial⟩

theorem a26404 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0660.g26404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26405 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0660.g26405 ⟨a26404, a26403, trivial, trivial, a26401, trivial⟩

theorem a26406 : GoodAt (mkPar 12 5) tab12 [3, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26406 ⟨trivial, trivial, trivial⟩

theorem a26407 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0660.g26407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26408 : GoodAt (mkPar 12 5) tab12 [4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26408 ⟨trivial, a26407, trivial⟩

theorem a26409 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0660.g26409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26410 : GoodAt (mkPar 12 5) tab12 [5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0660.g26410 ⟨trivial, trivial, trivial, trivial, a26409, trivial⟩

theorem a26411 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0660.g26411 ⟨a26410, a26408, a26406, trivial, trivial, a26405, trivial⟩

theorem a26412 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0660.g26412 ⟨a26411, a26399, a26392, trivial, trivial, a26388, trivial⟩

theorem a26413 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0660.g26413 ⟨a26412, a26366, a26348, trivial, trivial, a26338, trivial⟩

theorem a26414 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0660.g26414 ⟨a26413, a26291, trivial, trivial⟩

theorem a26415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26415 ⟨trivial, trivial, trivial⟩

theorem a26416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26416 ⟨trivial, a26415, trivial⟩

theorem a26417 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26417 ⟨trivial, a26416, trivial⟩

theorem a26418 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26418 ⟨trivial, trivial, trivial⟩

theorem a26419 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0660.g26419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26420 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0660.g26420 ⟨a26419, trivial, a26418, trivial⟩

theorem a26421 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26421 ⟨trivial, trivial, trivial⟩

theorem a26422 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26422 ⟨trivial, trivial, trivial⟩

theorem a26423 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26423 ⟨trivial, a26422, trivial⟩

theorem a26424 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0660.g26424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26425 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0660.g26425 ⟨trivial, trivial, trivial, trivial, trivial, a26424, trivial⟩

theorem a26426 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0660.g26426 ⟨a26425, a26423, a26421, trivial, trivial, a26420, trivial⟩

theorem a26427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0660.g26427 ⟨a26426, a26417, trivial, trivial⟩

theorem a26428 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26428 ⟨trivial, trivial, trivial⟩

theorem a26429 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0660.g26429 ⟨a26428, a26427, trivial⟩

theorem a26430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0660.g26430 ⟨a26429, a26414, trivial⟩

theorem a26431 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26431 ⟨trivial, trivial, trivial⟩

theorem a26432 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26432 ⟨trivial, a26431, trivial⟩

theorem a26433 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26433 ⟨trivial, a26432, trivial⟩

theorem a26434 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0660.g26434 ⟨trivial, trivial, trivial⟩

theorem a26435 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0660.g26435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26436 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0660.g26436 ⟨a26435, trivial, a26434, trivial⟩

theorem a26437 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0660.g26437 ⟨trivial, trivial, trivial, trivial⟩

theorem a26438 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26438 ⟨trivial, a26437, trivial⟩

theorem a26439 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0660.g26439 ⟨trivial, a26438, trivial⟩

theorem a26440 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0661.g26440 ⟨trivial, trivial, trivial⟩

theorem a26441 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0661.g26441 ⟨a26440, trivial⟩

theorem a26442 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0661.g26442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26443 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0661.g26443 ⟨trivial, trivial, trivial, trivial, trivial, a26442, trivial⟩

theorem a26444 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0661.g26444 ⟨a26443, a26441, a26439, trivial, trivial, a26436, trivial⟩

theorem a26445 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0661.g26445 ⟨a26444, a26433, trivial, trivial⟩

theorem a26446 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0661.g26446 ⟨trivial, trivial, trivial⟩

theorem a26447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26447 ⟨trivial, a26446, trivial⟩

theorem a26448 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26448 ⟨trivial, a26447, trivial⟩

theorem a26449 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0661.g26449 ⟨trivial, trivial, trivial⟩

theorem a26450 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0661.g26450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0661.g26451 ⟨a26450, trivial, a26449, trivial⟩

theorem a26452 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0661.g26452 ⟨trivial, trivial, trivial⟩

theorem a26453 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0661.g26453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26454 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0661.g26454 ⟨trivial, trivial, trivial, trivial, trivial, a26453, trivial⟩

theorem a26455 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0661.g26455 ⟨a26454, trivial, a26452, trivial, trivial, a26451, trivial⟩

theorem a26456 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0661.g26456 ⟨a26455, a26448, trivial, trivial⟩

theorem a26457 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26457 ⟨trivial, a26456, trivial⟩

theorem a26458 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0661.g26458 ⟨trivial, trivial, trivial, trivial⟩

theorem a26459 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0661.g26459 ⟨trivial, trivial, a26458, trivial⟩

theorem a26460 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0661.g26460 ⟨a26459, a26457, a26445, trivial⟩

theorem a26461 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0661.g26461 ⟨a26460, a26430, trivial⟩

theorem a26462 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0661.g26462 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0661.g26463 ⟨a26462, trivial, trivial, trivial⟩

theorem a26464 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26464 ⟨trivial, a26463, trivial⟩

theorem a26465 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26465 ⟨trivial, a26464, trivial⟩

theorem a26466 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26466 ⟨trivial, a26465, trivial⟩

theorem a26467 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0661.g26467 ⟨trivial, trivial, trivial⟩

theorem a26468 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26468 ⟨trivial, a26467, trivial⟩

theorem a26469 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26469 ⟨trivial, a26468, trivial⟩

theorem a26470 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0661.g26470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26471 ⟨trivial, a26470, trivial⟩

theorem a26472 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26472 ⟨trivial, a26471, trivial⟩

theorem a26473 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26473 ⟨trivial, a26472, trivial⟩

theorem a26474 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0661.g26474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26475 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0661.g26475 ⟨a26474, trivial, trivial, trivial, a26473, trivial⟩

theorem a26476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0661.g26476 ⟨a26475, a26469, trivial, a26466, trivial⟩

theorem a26477 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0661.g26477 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26478 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0661.g26478 ⟨trivial, a26477, trivial⟩

theorem a26479 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0661.g26479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0662.g26480 ⟨a26479, a26478, trivial, trivial, trivial, trivial⟩

theorem a26481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26481 ⟨trivial, a26480, trivial⟩

theorem a26482 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26482 ⟨trivial, a26481, trivial⟩

theorem a26483 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26483 ⟨trivial, a26482, trivial⟩

theorem a26484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0662.g26484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26485 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26485 ⟨trivial, a26484, trivial⟩

theorem a26486 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26486 ⟨trivial, a26485, trivial⟩

theorem a26487 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26487 ⟨trivial, a26486, trivial⟩

theorem a26488 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26488 ⟨trivial, a26487, trivial⟩

theorem a26489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0662.g26489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26490 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26490 ⟨trivial, a26489, trivial⟩

theorem a26491 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26491 ⟨trivial, a26490, trivial⟩

theorem a26492 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26492 ⟨trivial, a26491, trivial⟩

theorem a26493 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0662.g26493 ⟨trivial, trivial, trivial, trivial, trivial, a26492, trivial⟩

theorem a26494 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0662.g26494 ⟨a26493, a26488, trivial, trivial, a26483, trivial⟩

theorem a26495 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0662.g26495 ⟨a26494, a26476, trivial⟩

theorem a26496 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0662.g26496 ⟨trivial, trivial, trivial⟩

theorem a26497 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26497 ⟨trivial, a26496, trivial⟩

theorem a26498 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26498 ⟨trivial, a26497, trivial⟩

theorem a26499 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0662.g26499 ⟨a26498, trivial⟩

theorem a26500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0662.g26500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26501 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0662.g26501 ⟨trivial, trivial, trivial, trivial⟩

theorem a26502 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0662.g26502 ⟨trivial, trivial, trivial, trivial⟩

theorem a26503 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26503 ⟨trivial, a26502, trivial⟩

theorem a26504 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0662.g26504 ⟨trivial, a26503, a26501, trivial⟩

theorem a26505 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0662.g26505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26506 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0662.g26506 ⟨trivial, trivial, trivial, trivial⟩

theorem a26507 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0662.g26507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26508 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 94 Block0662.g26508 ⟨a26507, trivial, a26506, trivial, trivial, trivial, trivial, a26505, trivial⟩

theorem a26509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0662.g26509 ⟨a26508, a26504, trivial, a26500, trivial, trivial⟩

theorem a26510 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0662.g26510 ⟨trivial, trivial, trivial, trivial⟩

theorem a26511 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26511 ⟨trivial, a26510, trivial⟩

theorem a26512 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0662.g26512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0662.g26513 ⟨a26512, a26511, trivial, trivial, trivial, trivial⟩

theorem a26514 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26514 ⟨trivial, a26513, trivial⟩

theorem a26515 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0662.g26515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26516 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0662.g26516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26517 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0662.g26517 ⟨trivial, a26516, trivial⟩

theorem a26518 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0662.g26518 ⟨trivial, a26517, trivial, trivial, trivial, trivial, a26515, trivial⟩

theorem a26519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0662.g26519 ⟨a26518, a26514, trivial, a26509, trivial⟩

theorem a26520 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0663.g26520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26521 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26521 ⟨trivial, a26520, trivial⟩

theorem a26522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0663.g26522 ⟨trivial, a26521, trivial, trivial, trivial, trivial⟩

theorem a26523 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0663.g26523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26524 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26524 ⟨trivial, a26523, trivial⟩

theorem a26525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0663.g26525 ⟨trivial, a26524, trivial, trivial, a26522, trivial⟩

theorem a26526 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0663.g26526 ⟨a26525, a26519, trivial⟩

theorem a26527 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0663.g26527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26528 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26528 ⟨trivial, a26527, trivial⟩

theorem a26529 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0663.g26529 ⟨trivial, a26528, trivial, trivial, trivial, trivial⟩

theorem a26530 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0663.g26530 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26531 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26531 ⟨trivial, a26530, trivial⟩

theorem a26532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0663.g26532 ⟨trivial, a26531, trivial, trivial, trivial, trivial⟩

theorem a26533 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26533 ⟨trivial, a26532, trivial⟩

theorem a26534 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0663.g26534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26535 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0663.g26535 ⟨a26534, a26533, a26529, trivial⟩

theorem a26536 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0663.g26536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26537 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0663.g26537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26538 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26538 ⟨trivial, a26537, trivial⟩

theorem a26539 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0663.g26539 ⟨trivial, a26538, a26536, trivial⟩

theorem a26540 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26540 ⟨trivial, a26539, trivial⟩

theorem a26541 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0663.g26541 ⟨trivial, trivial, trivial, trivial⟩

theorem a26542 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0663.g26542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a26541, trivial⟩

theorem a26543 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0663.g26543 ⟨a26542, a26540, trivial, trivial, trivial, trivial, a26535, trivial⟩

theorem a26544 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0663.g26544 ⟨a26543, trivial, a26526, trivial⟩

theorem a26545 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0663.g26545 ⟨trivial, trivial, trivial, trivial⟩

theorem a26546 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0663.g26546 ⟨trivial, trivial, trivial, trivial⟩

theorem a26547 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26547 ⟨trivial, a26546, trivial⟩

theorem a26548 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0663.g26548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26549 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0663.g26549 ⟨a26548, a26547, trivial, a26545, trivial⟩

theorem a26550 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0663.g26550 ⟨trivial, trivial, trivial, trivial⟩

theorem a26551 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0663.g26551 ⟨trivial, trivial, trivial, trivial, a26550, trivial⟩

theorem a26552 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0663.g26552 ⟨a26551, a26549, trivial⟩

theorem a26553 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0663.g26553 ⟨trivial, trivial, trivial⟩

theorem a26554 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0663.g26554 ⟨trivial, trivial, trivial⟩

theorem a26555 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26555 ⟨trivial, a26554, trivial⟩

theorem a26556 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0663.g26556 ⟨trivial, a26555, trivial, trivial⟩

theorem a26557 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0663.g26557 ⟨trivial, trivial, trivial⟩

theorem a26558 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0663.g26558 ⟨trivial, a26557, trivial⟩

theorem a26559 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0663.g26559 ⟨trivial, a26558, a26556, a26553, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
