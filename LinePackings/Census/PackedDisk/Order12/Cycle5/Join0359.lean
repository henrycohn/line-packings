module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1436
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1437
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1438
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1439
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0358

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a57440 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1436.g57440 ⟨trivial, trivial, trivial, trivial⟩

theorem a57441 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57441 ⟨trivial, a57440, trivial⟩

theorem a57442 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1436.g57442 ⟨trivial, a57441, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1436.g57443 ⟨a57442, a57439, trivial, trivial, a57436, trivial⟩

theorem a57444 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1436.g57444 ⟨a57443, trivial, trivial⟩

theorem a57445 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1436.g57445 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1436.g57446 ⟨a57445, trivial, trivial⟩

theorem a57447 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57447 ⟨trivial, a57446, trivial⟩

theorem a57448 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1436.g57448 ⟨trivial, trivial, trivial⟩

theorem a57449 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57449 ⟨trivial, a57448, trivial⟩

theorem a57450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1436.g57450 ⟨trivial, a57449, trivial, trivial⟩

theorem a57451 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1436.g57451 ⟨trivial, trivial, trivial, trivial⟩

theorem a57452 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57452 ⟨trivial, a57451, trivial⟩

theorem a57453 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1436.g57453 ⟨trivial, a57452, trivial, trivial, trivial, a57450, trivial⟩

theorem a57454 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1436.g57454 ⟨a57453, a57447, a57444, trivial⟩

theorem a57455 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1436.g57455 ⟨trivial, trivial, trivial, trivial⟩

theorem a57456 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1436.g57456 ⟨a57455, trivial⟩

theorem a57457 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1436.g57457 ⟨a57456, trivial⟩

theorem a57458 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1436.g57458 ⟨a57457, trivial, trivial⟩

theorem a57459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1436.g57459 ⟨trivial, trivial, trivial, trivial⟩

theorem a57460 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57460 ⟨trivial, a57459, trivial⟩

theorem a57461 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1436.g57461 ⟨trivial, a57460, trivial, trivial⟩

theorem a57462 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57462 ⟨trivial, a57461, trivial⟩

theorem a57463 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1436.g57463 ⟨a57462, trivial⟩

theorem a57464 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1436.g57464 ⟨trivial, a57463, trivial, trivial⟩

theorem a57465 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1436.g57465 ⟨a57464, a57458, trivial⟩

theorem a57466 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1436.g57466 ⟨trivial, trivial, trivial⟩

theorem a57467 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1436.g57467 ⟨trivial, trivial, trivial⟩

theorem a57468 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57468 ⟨trivial, a57467, trivial⟩

theorem a57469 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1436.g57469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57470 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1436.g57470 ⟨a57469, a57468, trivial, trivial, trivial, trivial⟩

theorem a57471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1436.g57471 ⟨a57470, a57466, trivial, trivial⟩

theorem a57472 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1436.g57472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1436.g57473 ⟨a57472, trivial, trivial, trivial⟩

theorem a57474 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1436.g57474 ⟨trivial, trivial, trivial⟩

theorem a57475 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1436.g57475 ⟨trivial, a57474, trivial⟩

theorem a57476 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1436.g57476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57477 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1436.g57477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a57476, trivial⟩

theorem a57478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1436.g57478 ⟨a57477, a57475, trivial, trivial, a57473, trivial⟩

theorem a57479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1436.g57479 ⟨a57478, a57471, trivial⟩

theorem a57480 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1437.g57480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57481 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1437.g57481 ⟨a57480, trivial, trivial, trivial⟩

theorem a57482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1437.g57482 ⟨trivial, trivial, trivial, trivial⟩

theorem a57483 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57483 ⟨trivial, a57482, trivial⟩

theorem a57484 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1437.g57484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1437.g57485 ⟨a57484, a57483, a57481, trivial⟩

theorem a57486 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1437.g57486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57487 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57487 ⟨trivial, a57486, trivial⟩

theorem a57488 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57488 ⟨trivial, a57487, trivial⟩

theorem a57489 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1437.g57489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57490 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1437.g57490 ⟨trivial, trivial, trivial, trivial⟩

theorem a57491 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57491 ⟨trivial, a57490, trivial⟩

theorem a57492 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1437.g57492 ⟨trivial, a57491, trivial, trivial, trivial, trivial, a57489, trivial⟩

theorem a57493 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1437.g57493 ⟨a57492, a57488, trivial, trivial, a57485, trivial⟩

theorem a57494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1437.g57494 ⟨a57493, a57479, trivial⟩

theorem a57495 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1437.g57495 ⟨trivial, trivial, trivial⟩

theorem a57496 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57496 ⟨trivial, a57495, trivial⟩

theorem a57497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1437.g57497 ⟨a57496, a57494, trivial⟩

theorem a57498 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1437.g57498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1437.g57499 ⟨a57498, trivial, trivial, trivial⟩

theorem a57500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1437.g57500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57501 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1437.g57501 ⟨a57500, a57499, trivial⟩

theorem a57502 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1437.g57502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57503 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1437.g57503 ⟨a57502, a57501, trivial⟩

theorem a57504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1437.g57504 ⟨trivial, trivial, trivial, trivial⟩

theorem a57505 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1437.g57505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57506 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1437.g57506 ⟨a57505, a57504, trivial⟩

theorem a57507 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1437.g57507 ⟨trivial, trivial, trivial, trivial⟩

theorem a57508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57508 ⟨trivial, a57507, trivial⟩

theorem a57509 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57509 ⟨trivial, a57508, trivial⟩

theorem a57510 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1437.g57510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57511 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1437.g57511 ⟨a57510, a57509, a57506, trivial⟩

theorem a57512 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57512 ⟨trivial, a57511, trivial⟩

theorem a57513 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1437.g57513 ⟨trivial, trivial, trivial, trivial⟩

theorem a57514 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1437.g57514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57515 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1437.g57515 ⟨trivial, a57514, trivial⟩

theorem a57516 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1437.g57516 ⟨trivial, a57515, trivial, trivial, trivial, trivial, trivial, a57513, trivial⟩

theorem a57517 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1437.g57517 ⟨a57516, a57512, trivial, trivial, trivial, a57503, trivial⟩

theorem a57518 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1437.g57518 ⟨a57517, a57497, trivial, trivial⟩

theorem a57519 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1437.g57519 ⟨trivial, trivial, trivial, trivial⟩

theorem a57520 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1438.g57520 ⟨trivial, trivial, trivial, trivial⟩

theorem a57521 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57521 ⟨trivial, a57520, trivial⟩

theorem a57522 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1438.g57522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1438.g57523 ⟨a57522, a57521, trivial⟩

theorem a57524 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57524 ⟨trivial, a57523, trivial⟩

theorem a57525 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1438.g57525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1438.g57526 ⟨a57525, a57524, a57519, trivial, trivial⟩

theorem a57527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1438.g57527 ⟨trivial, trivial, trivial⟩

theorem a57528 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1438.g57528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57529 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1438.g57529 ⟨a57528, trivial, a57527, trivial⟩

theorem a57530 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57530 ⟨trivial, a57529, trivial⟩

theorem a57531 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1438.g57531 ⟨trivial, a57530, trivial, trivial, trivial⟩

theorem a57532 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57532 ⟨trivial, a57531, trivial⟩

theorem a57533 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1438.g57533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57534 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1438.g57534 ⟨a57533, a57532, trivial, trivial, a57526, trivial⟩

theorem a57535 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1438.g57535 ⟨a57534, a57518, trivial⟩

theorem a57536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1438.g57536 ⟨trivial, trivial, trivial⟩

theorem a57537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57537 ⟨trivial, a57536, trivial⟩

theorem a57538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1438.g57538 ⟨trivial, a57537, trivial, trivial⟩

theorem a57539 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57539 ⟨trivial, a57538, trivial⟩

theorem a57540 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57540 ⟨trivial, a57539, trivial⟩

theorem a57541 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1438.g57541 ⟨a57540, a57535, trivial⟩

theorem a57542 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1438.g57542 ⟨trivial, trivial, trivial⟩

theorem a57543 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57543 ⟨trivial, a57542, trivial⟩

theorem a57544 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1438.g57544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1438.g57545 ⟨a57544, a57543, trivial, trivial⟩

theorem a57546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1438.g57546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57547 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1438.g57547 ⟨a57546, a57545, trivial⟩

theorem a57548 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1438.g57548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1438.g57549 ⟨a57548, a57547, trivial⟩

theorem a57550 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57550 ⟨trivial, a57549, trivial⟩

theorem a57551 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1438.g57551 ⟨trivial, trivial, trivial, trivial⟩

theorem a57552 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57552 ⟨trivial, a57551, trivial⟩

theorem a57553 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1438.g57553 ⟨trivial, a57552, trivial, trivial, trivial, trivial, trivial⟩

theorem a57554 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1438.g57554 ⟨a57553, a57550, trivial, trivial⟩

theorem a57555 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1438.g57555 ⟨trivial, trivial, trivial, trivial⟩

theorem a57556 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1438.g57556 ⟨trivial, a57555, trivial⟩

theorem a57557 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1438.g57557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57558 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1438.g57558 ⟨a57557, a57556, trivial, a57554, trivial⟩

theorem a57559 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1438.g57559 ⟨trivial, trivial, trivial⟩

theorem a57560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1439.g57560 ⟨trivial, trivial, a57559, trivial⟩

theorem a57561 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1439.g57561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1439.g57562 ⟨a57561, trivial, trivial, trivial, trivial⟩

theorem a57563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1439.g57563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57564 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1439.g57564 ⟨a57563, a57562, trivial⟩

theorem a57565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1439.g57565 ⟨trivial, trivial, trivial, trivial⟩

theorem a57566 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1439.g57566 ⟨trivial, trivial, trivial, trivial⟩

theorem a57567 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1439.g57567 ⟨trivial, trivial, trivial⟩

theorem a57568 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57568 ⟨trivial, a57567, trivial⟩

theorem a57569 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1439.g57569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57570 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1439.g57570 ⟨a57569, a57568, a57566, trivial, trivial, a57565, trivial⟩

theorem a57571 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1439.g57571 ⟨a57570, a57564, trivial⟩

theorem a57572 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57572 ⟨trivial, a57571, trivial⟩

theorem a57573 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1439.g57573 ⟨trivial, trivial, trivial⟩

theorem a57574 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57574 ⟨trivial, a57573, trivial⟩

theorem a57575 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1439.g57575 ⟨trivial, trivial, trivial, trivial⟩

theorem a57576 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57576 ⟨trivial, a57575, trivial⟩

theorem a57577 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1439.g57577 ⟨trivial, a57576, trivial, trivial, trivial, trivial, a57574, trivial⟩

theorem a57578 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1439.g57578 ⟨a57577, a57572, a57560, trivial, trivial⟩

theorem a57579 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1439.g57579 ⟨trivial, trivial, trivial⟩

theorem a57580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57580 ⟨trivial, a57579, trivial⟩

theorem a57581 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57581 ⟨trivial, a57580, trivial⟩

theorem a57582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1439.g57582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57583 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1439.g57583 ⟨a57582, trivial, trivial⟩

theorem a57584 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1439.g57584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57585 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1439.g57585 ⟨a57584, a57583, trivial⟩

theorem a57586 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57586 ⟨trivial, a57585, trivial⟩

theorem a57587 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1439.g57587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1439.g57588 ⟨a57587, a57586, a57581, trivial, trivial⟩

theorem a57589 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57589 ⟨trivial, a57588, trivial⟩

theorem a57590 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1439.g57590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57591 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1439.g57591 ⟨trivial, trivial, trivial, trivial, trivial, a57590, trivial⟩

theorem a57592 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1439.g57592 ⟨a57591, a57589, a57578, trivial⟩

theorem a57593 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1439.g57593 ⟨trivial, trivial, trivial, trivial⟩

theorem a57594 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1439.g57594 ⟨a57593, trivial⟩

theorem a57595 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1439.g57595 ⟨a57594, a57592, trivial⟩

theorem a57596 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1439.g57596 ⟨trivial, trivial, trivial⟩

theorem a57597 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57597 ⟨trivial, a57596, trivial⟩

theorem a57598 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1439.g57598 ⟨trivial, a57597, trivial⟩

theorem a57599 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1439.g57599 ⟨trivial, a57598, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
