module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1412
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1413
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1414
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1415
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0352

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56480 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1412.g56480 ⟨trivial, trivial, trivial, a56479, trivial⟩

theorem a56481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56482 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1412.g56482 ⟨trivial, a56481, trivial⟩

theorem a56483 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1412.g56483 ⟨trivial, a56482, a56480, trivial⟩

theorem a56484 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1412.g56484 ⟨trivial, a56483, trivial⟩

theorem a56485 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56486 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1412.g56486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56485, trivial⟩

theorem a56487 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1412.g56487 ⟨a56486, a56484, trivial, a56478, trivial, trivial, trivial, a56477, trivial⟩

theorem a56488 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1412.g56488 ⟨a56487, a56470, a56460, a56456, trivial, trivial, a56451, trivial⟩

theorem a56489 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1412.g56489 ⟨a56488, a56432, trivial, trivial⟩

theorem a56490 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56491 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1412.g56491 ⟨trivial, a56490, trivial⟩

theorem a56492 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1412.g56492 ⟨a56491, trivial⟩

theorem a56493 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56494 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56495 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1412.g56495 ⟨trivial, a56494, trivial⟩

theorem a56496 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1412.g56496 ⟨trivial, a56495, a56493, trivial⟩

theorem a56497 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1412.g56497 ⟨a56496, a56492, trivial⟩

theorem a56498 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1412.g56498 ⟨trivial, trivial, trivial⟩

theorem a56499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1412.g56499 ⟨trivial, trivial, a56498, trivial⟩

theorem a56500 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1412.g56500 ⟨trivial, trivial, trivial⟩

theorem a56501 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56502 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1412.g56502 ⟨a56501, a56500, a56499, trivial⟩

theorem a56503 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1412.g56504 ⟨a56503, trivial, trivial, trivial, trivial⟩

theorem a56505 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1412.g56505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1412.g56506 ⟨a56505, trivial, trivial, trivial, trivial, trivial⟩

theorem a56507 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1412.g56507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1412.g56508 ⟨a56507, trivial, trivial, trivial, a56506, trivial⟩

theorem a56509 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1412.g56509 ⟨a56508, a56504, trivial⟩

theorem a56510 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1412.g56510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56511 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1412.g56511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56512 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1412.g56512 ⟨trivial, a56511, trivial⟩

theorem a56513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1412.g56513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56514 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1412.g56514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56513, trivial⟩

theorem a56515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1412.g56515 ⟨a56514, a56512, a56510, trivial⟩

theorem a56516 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1412.g56516 ⟨trivial, trivial, trivial, trivial⟩

theorem a56517 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1412.g56517 ⟨trivial, a56516, trivial⟩

theorem a56518 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1412.g56518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56519 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1412.g56519 ⟨trivial, trivial, trivial, trivial, trivial, a56518, trivial⟩

theorem a56520 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1413.g56520 ⟨a56519, a56517, trivial, trivial, a56515, trivial⟩

theorem a56521 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1413.g56521 ⟨a56520, a56509, trivial⟩

theorem a56522 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1413.g56522 ⟨trivial, trivial, trivial⟩

theorem a56523 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1413.g56523 ⟨trivial, a56522, trivial⟩

theorem a56524 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1413.g56524 ⟨a56523, a56521, trivial⟩

theorem a56525 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1413.g56525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56526 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1413.g56526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56527 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1413.g56527 ⟨a56526, trivial, trivial, trivial, a56525, trivial⟩

theorem a56528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1413.g56528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1413.g56529 ⟨trivial, trivial, trivial, trivial, trivial, a56528, trivial⟩

theorem a56530 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1413.g56530 ⟨a56529, a56527, trivial⟩

theorem a56531 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1413.g56531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56532 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1413.g56532 ⟨trivial, trivial, a56531, trivial⟩

theorem a56533 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1413.g56533 ⟨trivial, trivial, trivial, trivial⟩

theorem a56534 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1413.g56534 ⟨trivial, a56533, trivial⟩

theorem a56535 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1413.g56535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56536 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1413.g56536 ⟨a56535, a56534, trivial, trivial, trivial, trivial, a56532, trivial⟩

theorem a56537 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1413.g56537 ⟨a56536, trivial, a56530, trivial⟩

theorem a56538 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1413.g56538 ⟨trivial, trivial, trivial, trivial⟩

theorem a56539 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1413.g56539 ⟨trivial, trivial, a56538, trivial⟩

theorem a56540 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1413.g56540 ⟨trivial, trivial, trivial, trivial⟩

theorem a56541 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1413.g56541 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56542 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1413.g56542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56543 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1413.g56543 ⟨a56542, trivial, a56541, trivial⟩

theorem a56544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1413.g56544 ⟨trivial, trivial, trivial, trivial⟩

theorem a56545 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1413.g56545 ⟨trivial, a56544, trivial⟩

theorem a56546 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1413.g56546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56547 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1413.g56547 ⟨trivial, trivial, trivial, trivial, trivial, a56546, trivial⟩

theorem a56548 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1413.g56548 ⟨a56547, a56545, a56543, trivial⟩

theorem a56549 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1413.g56549 ⟨trivial, a56548, trivial⟩

theorem a56550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1413.g56550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56551 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1413.g56551 ⟨trivial, trivial, a56550, trivial⟩

theorem a56552 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1413.g56552 ⟨trivial, trivial, trivial, trivial⟩

theorem a56553 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1413.g56553 ⟨trivial, a56552, trivial⟩

theorem a56554 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1413.g56554 ⟨trivial, a56553, trivial, a56551, trivial⟩

theorem a56555 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1413.g56555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56556 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1413.g56556 ⟨trivial, trivial, trivial, a56555, trivial⟩

theorem a56557 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1413.g56557 ⟨trivial, a56556, trivial⟩

theorem a56558 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1413.g56558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56559 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1413.g56559 ⟨a56558, a56557, trivial, trivial, trivial, trivial, a56554, trivial⟩

theorem a56560 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1414.g56560 ⟨a56559, a56549, a56540, a56539, trivial, trivial, a56537, trivial⟩

theorem a56561 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1414.g56561 ⟨a56560, a56524, a56502, trivial, trivial⟩

theorem a56562 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1414.g56562 ⟨trivial, trivial, trivial⟩

theorem a56563 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1414.g56563 ⟨trivial, a56562, trivial⟩

theorem a56564 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1414.g56564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56565 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1414.g56565 ⟨a56564, a56563, trivial, trivial, trivial⟩

theorem a56566 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1414.g56566 ⟨trivial, a56565, trivial⟩

theorem a56567 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1414.g56567 ⟨a56566, a56561, trivial⟩

theorem a56568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1414.g56568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56569 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1414.g56569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56570 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1414.g56570 ⟨a56569, trivial, trivial, a56568, trivial⟩

theorem a56571 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1414.g56571 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56572 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1414.g56572 ⟨trivial, trivial, trivial, trivial, a56571, trivial⟩

theorem a56573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1414.g56573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56574 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1414.g56574 ⟨a56573, a56572, trivial⟩

theorem a56575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1414.g56575 ⟨trivial, trivial, trivial, trivial⟩

theorem a56576 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1414.g56576 ⟨trivial, trivial, trivial, trivial, a56575, trivial⟩

theorem a56577 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1414.g56577 ⟨a56576, a56574, trivial⟩

theorem a56578 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1414.g56578 ⟨trivial, a56577, trivial⟩

theorem a56579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1414.g56579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56580 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1414.g56580 ⟨trivial, a56579, trivial⟩

theorem a56581 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1414.g56581 ⟨trivial, trivial, a56580, trivial⟩

theorem a56582 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1414.g56582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56583 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1414.g56583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56584 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1414.g56584 ⟨trivial, trivial, a56583, trivial⟩

theorem a56585 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1414.g56585 ⟨trivial, trivial, a56584, trivial⟩

theorem a56586 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1414.g56586 ⟨trivial, a56585, trivial⟩

theorem a56587 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1414.g56587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56588 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 54 Block1414.g56588 ⟨a56587, a56586, trivial, trivial, a56582, trivial, trivial, a56581, trivial⟩

theorem a56589 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1414.g56589 ⟨a56588, a56578, a56570, trivial, trivial⟩

theorem a56590 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1414.g56590 ⟨trivial, trivial, trivial, trivial⟩

theorem a56591 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1414.g56591 ⟨a56590, trivial, trivial⟩

theorem a56592 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1414.g56592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56593 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1414.g56593 ⟨trivial, trivial, trivial⟩

theorem a56594 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1414.g56594 ⟨trivial, trivial, a56593, trivial⟩

theorem a56595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1414.g56595 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56596 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1414.g56596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56597 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1414.g56597 ⟨a56596, trivial, a56595, trivial⟩

theorem a56598 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1414.g56598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56599 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1414.g56599 ⟨trivial, trivial, trivial, trivial, trivial, a56598, trivial⟩

theorem a56600 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1415.g56600 ⟨a56599, trivial, a56597, trivial⟩

theorem a56601 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56601 ⟨trivial, a56600, trivial⟩

theorem a56602 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1415.g56602 ⟨trivial, trivial, trivial, trivial⟩

theorem a56603 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1415.g56603 ⟨trivial, trivial, trivial, a56602, trivial⟩

theorem a56604 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1415.g56604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56605 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56605 ⟨trivial, a56604, trivial⟩

theorem a56606 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1415.g56606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56607 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1415.g56607 ⟨a56606, a56605, trivial, trivial, trivial, trivial, trivial, a56603, trivial⟩

theorem a56608 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1415.g56608 ⟨a56607, a56601, a56594, a56592, trivial, trivial⟩

theorem a56609 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56609 ⟨trivial, a56608, trivial⟩

theorem a56610 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1415.g56610 ⟨trivial, trivial, trivial, trivial⟩

theorem a56611 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1415.g56611 ⟨trivial, trivial, a56610, trivial⟩

theorem a56612 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56612 ⟨trivial, a56611, trivial⟩

theorem a56613 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1415.g56613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56614 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1415.g56614 ⟨a56613, a56612, trivial, trivial, trivial, trivial⟩

theorem a56615 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1415.g56615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56616 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56616 ⟨trivial, a56615, trivial⟩

theorem a56617 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1415.g56617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56618 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1415.g56618 ⟨a56617, a56616, trivial, trivial, trivial, trivial, trivial⟩

theorem a56619 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56619 ⟨trivial, a56618, trivial⟩

theorem a56620 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1415.g56620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56621 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1415.g56621 ⟨a56620, a56619, trivial, trivial, trivial, trivial, a56614, trivial⟩

theorem a56622 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1415.g56622 ⟨a56621, a56609, a56591, trivial, trivial, trivial, a56589, trivial⟩

theorem a56623 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1415.g56623 ⟨a56622, a56567, a56497, trivial, trivial, a56489, trivial⟩

theorem a56624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1415.g56624 ⟨a56623, a56419, trivial, trivial⟩

theorem a56625 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1415.g56625 ⟨trivial, trivial, trivial, trivial⟩

theorem a56626 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1415.g56626 ⟨a56625, trivial, trivial⟩

theorem a56627 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1415.g56627 ⟨trivial, trivial, trivial⟩

theorem a56628 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56628 ⟨trivial, a56627, trivial⟩

theorem a56629 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56629 ⟨trivial, a56628, trivial⟩

theorem a56630 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1415.g56630 ⟨trivial, trivial, trivial⟩

theorem a56631 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1415.g56631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56632 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1415.g56632 ⟨a56631, trivial, a56630, trivial⟩

theorem a56633 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1415.g56633 ⟨trivial, trivial, trivial⟩

theorem a56634 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1415.g56634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56635 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1415.g56635 ⟨trivial, trivial, trivial, trivial, trivial, a56634, trivial⟩

theorem a56636 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1415.g56636 ⟨a56635, trivial, a56633, trivial, trivial, a56632, trivial⟩

theorem a56637 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1415.g56637 ⟨a56636, a56629, trivial, trivial⟩

theorem a56638 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1415.g56638 ⟨trivial, a56637, trivial⟩

theorem a56639 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1415.g56639 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
