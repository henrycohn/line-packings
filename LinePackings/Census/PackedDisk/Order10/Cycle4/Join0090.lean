module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0360
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0361
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0362
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0363
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0088
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0089

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a14400 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0360.g14400 ⟨trivial, trivial, a14399, trivial⟩

theorem a14401 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0360.g14401 ⟨trivial, trivial, trivial, trivial⟩

theorem a14402 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0360.g14402 ⟨trivial, trivial, trivial, trivial⟩

theorem a14403 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0360.g14403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14402, trivial⟩

theorem a14404 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0360.g14404 ⟨a14403, a14401, trivial, trivial, trivial⟩

theorem a14405 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0360.g14405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14406 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0360.g14406 ⟨trivial, trivial, a14405, trivial⟩

theorem a14407 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0360.g14407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14408 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0360.g14408 ⟨trivial, trivial, trivial, trivial⟩

theorem a14409 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0360.g14409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14410 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 46 Block0360.g14410 ⟨a14409, trivial, a14408, trivial, trivial, trivial, a14407, trivial⟩

theorem a14411 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 4 Block0360.g14411 ⟨a14410, trivial, a14406, a14404, trivial⟩

theorem a14412 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0360.g14412 ⟨trivial, a14411, trivial⟩

theorem a14413 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0360.g14413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14414 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0360.g14414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14415 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0360.g14415 ⟨trivial, trivial, trivial, trivial, a14414, trivial⟩

theorem a14416 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0360.g14416 ⟨trivial, a14415, trivial⟩

theorem a14417 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0360.g14417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14418 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0360.g14418 ⟨a14417, a14416, trivial, trivial, trivial, trivial, trivial, a14413, trivial⟩

theorem a14419 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0360.g14419 ⟨a14418, a14412, a14400, a14398, trivial, trivial⟩

theorem a14420 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0360.g14420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14421 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0360.g14421 ⟨a14420, trivial⟩

theorem a14422 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0360.g14422 ⟨a14421, a14419, trivial⟩

theorem a14423 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0360.g14423 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14424 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0360.g14424 ⟨trivial, trivial, trivial, a14423, trivial⟩

theorem a14425 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0360.g14425 ⟨trivial, a14424, trivial⟩

theorem a14426 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0360.g14426 ⟨trivial, a14425, trivial, trivial, trivial, trivial⟩

theorem a14427 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0360.g14427 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14428 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0360.g14428 ⟨trivial, trivial, trivial, trivial, a14427, trivial⟩

theorem a14429 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0360.g14429 ⟨trivial, a14428, trivial⟩

theorem a14430 : GoodAt (mkPar 10 4) tab10 [5, 0, 2, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0360.g14430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14431 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block0360.g14431 ⟨a14430, a14429, trivial, trivial, trivial, trivial, trivial⟩

theorem a14432 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0360.g14432 ⟨a14431, trivial⟩

theorem a14433 : GoodAt (mkPar 10 4) tab10 [3, 3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0360.g14433 ⟨trivial, a14432, trivial, a14426, trivial⟩

theorem a14434 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0360.g14434 ⟨a14433, a14422, trivial, a14397, trivial⟩

theorem a14435 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0360.g14435 ⟨a14434, a14381, trivial, a14321, trivial⟩

theorem a14436 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0360.g14436 ⟨a14435, trivial, a14245, trivial⟩

theorem a14437 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0360.g14437 ⟨a14436, a14149, trivial⟩

theorem a14438 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0360.g14438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14439 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0360.g14439 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14440 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0361.g14440 ⟨a14439, a14438, trivial⟩

theorem a14441 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14441 ⟨trivial, a14440, trivial⟩

theorem a14442 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0361.g14442 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14443 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14443 ⟨trivial, a14442, trivial⟩

theorem a14444 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0361.g14444 ⟨trivial, trivial, trivial, trivial⟩

theorem a14445 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14445 ⟨trivial, a14444, trivial⟩

theorem a14446 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0361.g14446 ⟨trivial, trivial, trivial, trivial⟩

theorem a14447 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0361.g14447 ⟨trivial, trivial, trivial, a14446, trivial⟩

theorem a14448 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0361.g14448 ⟨a14447, a14445, trivial, a14443, trivial⟩

theorem a14449 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0361.g14449 ⟨a14448, a14441, trivial, trivial⟩

theorem a14450 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0361.g14450 ⟨trivial, trivial, trivial, trivial⟩

theorem a14451 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14451 ⟨trivial, a14450, trivial⟩

theorem a14452 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0361.g14452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14453 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0361.g14453 ⟨a14452, a14451, trivial, trivial, trivial, trivial⟩

theorem a14454 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14454 ⟨trivial, a14453, trivial⟩

theorem a14455 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0361.g14455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14456 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0361.g14456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14457 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14457 ⟨trivial, a14456, trivial⟩

theorem a14458 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block0361.g14458 ⟨trivial, a14457, trivial, trivial, a14455, trivial⟩

theorem a14459 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0361.g14459 ⟨a14458, a14454, trivial, trivial, trivial⟩

theorem a14460 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0361.g14460 ⟨a14459, a14449, trivial⟩

theorem a14461 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0361.g14461 ⟨trivial, trivial, trivial⟩

theorem a14462 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14462 ⟨trivial, a14461, trivial⟩

theorem a14463 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0361.g14463 ⟨trivial, a14462, trivial, trivial, trivial, trivial⟩

theorem a14464 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14464 ⟨trivial, a14463, trivial⟩

theorem a14465 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0361.g14465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14466 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14466 ⟨trivial, a14465, trivial⟩

theorem a14467 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0361.g14467 ⟨trivial, a14466, trivial, trivial⟩

theorem a14468 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0361.g14468 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14469 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14469 ⟨trivial, a14468, trivial⟩

theorem a14470 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0361.g14470 ⟨trivial, a14469, trivial, trivial, trivial, a14467, trivial⟩

theorem a14471 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0361.g14471 ⟨a14470, trivial, trivial, a14464, trivial⟩

theorem a14472 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0361.g14472 ⟨a14471, a14460, trivial⟩

theorem a14473 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0361.g14473 ⟨trivial, trivial, trivial, trivial⟩

theorem a14474 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0361.g14474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14475 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0361.g14475 ⟨a14474, a14473, trivial⟩

theorem a14476 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0361.g14476 ⟨trivial, trivial, trivial⟩

theorem a14477 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14477 ⟨trivial, a14476, trivial⟩

theorem a14478 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0361.g14478 ⟨trivial, trivial, trivial, trivial⟩

theorem a14479 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0361.g14479 ⟨trivial, a14478, trivial⟩

theorem a14480 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0362.g14480 ⟨trivial, a14479, trivial, trivial, trivial, trivial⟩

theorem a14481 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0362.g14481 ⟨a14480, a14477, a14475, trivial⟩

theorem a14482 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0362.g14482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14483 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14483 ⟨trivial, a14482, trivial⟩

theorem a14484 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0362.g14484 ⟨trivial, a14483, trivial, trivial⟩

theorem a14485 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14485 ⟨trivial, a14484, trivial⟩

theorem a14486 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14486 ⟨trivial, a14485, trivial⟩

theorem a14487 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0362.g14487 ⟨trivial, trivial, trivial, trivial⟩

theorem a14488 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0362.g14488 ⟨trivial, trivial, trivial, trivial⟩

theorem a14489 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14489 ⟨trivial, a14488, trivial⟩

theorem a14490 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0362.g14490 ⟨trivial, a14489, trivial, a14487, trivial⟩

theorem a14491 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0362.g14491 ⟨trivial, trivial, trivial, trivial⟩

theorem a14492 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14492 ⟨trivial, a14491, trivial⟩

theorem a14493 : GoodAt (mkPar 10 4) tab10 [7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0362.g14493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14494 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0362.g14494 ⟨a14493, a14492, trivial, trivial, trivial, trivial, trivial, a14490, trivial⟩

theorem a14495 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0362.g14495 ⟨a14494, a14486, trivial, trivial, a14481, trivial⟩

theorem a14496 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0362.g14496 ⟨a14495, a14472, trivial⟩

theorem a14497 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0362.g14497 ⟨trivial, trivial, trivial⟩

theorem a14498 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0362.g14498 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14499 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0362.g14499 ⟨a14498, trivial, trivial, trivial⟩

theorem a14500 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0362.g14500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14501 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0362.g14501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14502 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0362.g14502 ⟨a14501, trivial, trivial, trivial, a14500, trivial⟩

theorem a14503 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0362.g14503 ⟨a14502, a14499, trivial⟩

theorem a14504 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14504 ⟨trivial, a14503, trivial⟩

theorem a14505 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0362.g14505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14506 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0362.g14506 ⟨a14505, a14504, a14497, trivial⟩

theorem a14507 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0362.g14507 ⟨trivial, trivial, trivial⟩

theorem a14508 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0362.g14508 ⟨trivial, trivial, trivial⟩

theorem a14509 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0362.g14509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14510 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0362.g14510 ⟨a14509, trivial, trivial, a14508, trivial⟩

theorem a14511 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0362.g14511 ⟨a14510, a14507, trivial, trivial⟩

theorem a14512 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0362.g14512 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14513 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14513 ⟨trivial, a14512, trivial⟩

theorem a14514 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0362.g14514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14515 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0362.g14515 ⟨a14514, a14513, trivial, trivial, trivial⟩

theorem a14516 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0362.g14516 ⟨a14515, a14511, trivial⟩

theorem a14517 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0362.g14517 ⟨trivial, trivial, trivial⟩

theorem a14518 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0362.g14518 ⟨trivial, a14517, trivial⟩

theorem a14519 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0362.g14519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14520 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0363.g14520 ⟨a14519, a14518, trivial, trivial, trivial, trivial⟩

theorem a14521 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0363.g14521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14522 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0363.g14522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14523 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14523 ⟨trivial, a14522, trivial⟩

theorem a14524 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0363.g14524 ⟨trivial, a14523, trivial, trivial, trivial, trivial, a14521, trivial⟩

theorem a14525 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0363.g14525 ⟨a14524, a14520, trivial⟩

theorem a14526 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0363.g14526 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14527 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0363.g14527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14528 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14528 ⟨trivial, a14527, trivial⟩

theorem a14529 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0363.g14529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14530 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0363.g14530 ⟨a14529, a14528, a14526, trivial⟩

theorem a14531 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14531 ⟨trivial, a14530, trivial⟩

theorem a14532 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0363.g14532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14533 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0363.g14533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14534 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14534 ⟨trivial, a14533, trivial⟩

theorem a14535 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0363.g14535 ⟨trivial, a14534, a14532, trivial⟩

theorem a14536 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0363.g14536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14537 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14537 ⟨trivial, a14536, trivial⟩

theorem a14538 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0363.g14538 ⟨trivial, a14537, trivial, trivial, trivial, a14535, trivial⟩

theorem a14539 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0363.g14539 ⟨a14538, a14531, trivial, trivial, a14525, trivial⟩

theorem a14540 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0363.g14540 ⟨a14539, a14516, trivial⟩

theorem a14541 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0363.g14541 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14542 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0363.g14542 ⟨a14541, trivial, trivial⟩

theorem a14543 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0363.g14543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14544 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0363.g14544 ⟨a14543, trivial, trivial, trivial, trivial⟩

theorem a14545 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0363.g14545 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14546 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0363.g14546 ⟨trivial, trivial, trivial, trivial, trivial, a14545, trivial⟩

theorem a14547 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0363.g14547 ⟨a14546, a14544, trivial⟩

theorem a14548 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14548 ⟨trivial, a14547, trivial⟩

theorem a14549 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0363.g14549 ⟨trivial, trivial, trivial, trivial⟩

theorem a14550 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14550 ⟨trivial, a14549, trivial⟩

theorem a14551 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0363.g14551 ⟨trivial, a14550, trivial, trivial, trivial, trivial, trivial⟩

theorem a14552 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0363.g14552 ⟨a14551, a14548, a14542, trivial⟩

theorem a14553 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0363.g14553 ⟨trivial, trivial, trivial, trivial⟩

theorem a14554 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0363.g14554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14555 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0363.g14555 ⟨a14554, trivial, trivial, trivial⟩

theorem a14556 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14556 ⟨trivial, a14555, trivial⟩

theorem a14557 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0363.g14557 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14558 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0363.g14558 ⟨a14557, a14556, a14553, trivial⟩

theorem a14559 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0363.g14559 ⟨trivial, a14558, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
