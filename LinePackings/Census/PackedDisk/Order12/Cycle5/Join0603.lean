module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2412
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2413
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2414
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2415
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0602

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96480 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2412.g96480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96481 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96481 ⟨trivial, a96480, trivial⟩

theorem a96482 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2412.g96482 ⟨trivial, a96481, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96483 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2412.g96483 ⟨a96482, a96479, trivial, trivial, trivial⟩

theorem a96484 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96484 ⟨trivial, a96483, trivial⟩

theorem a96485 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2412.g96485 ⟨trivial, a96484, a96473, trivial⟩

theorem a96486 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96486 ⟨trivial, trivial, trivial, trivial⟩

theorem a96487 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96487 ⟨trivial, a96486, trivial⟩

theorem a96488 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2412.g96488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2412.g96489 ⟨a96488, a96487, trivial⟩

theorem a96490 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96490 ⟨trivial, a96489, trivial⟩

theorem a96491 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96491 ⟨trivial, trivial, trivial, trivial⟩

theorem a96492 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96492 ⟨trivial, a96491, trivial⟩

theorem a96493 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2412.g96493 ⟨trivial, a96492, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96494 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2412.g96494 ⟨a96493, a96490, trivial, trivial⟩

theorem a96495 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96495 ⟨trivial, a96494, trivial⟩

theorem a96496 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96496 ⟨trivial, trivial, trivial, trivial⟩

theorem a96497 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96497 ⟨trivial, a96496, trivial⟩

theorem a96498 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2412.g96498 ⟨trivial, a96497, trivial, trivial, trivial⟩

theorem a96499 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2412.g96499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96500 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2412.g96500 ⟨a96499, trivial⟩

theorem a96501 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2412.g96501 ⟨trivial, trivial, a96500, trivial⟩

theorem a96502 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96502 ⟨trivial, trivial, trivial, trivial⟩

theorem a96503 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96503 ⟨trivial, trivial, trivial, trivial⟩

theorem a96504 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2412.g96504 ⟨trivial, trivial, a96503, a96502, trivial⟩

theorem a96505 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96505 ⟨trivial, a96504, trivial⟩

theorem a96506 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2412.g96506 ⟨trivial, a96505, trivial, trivial, trivial, trivial⟩

theorem a96507 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2412.g96507 ⟨a96506, trivial⟩

theorem a96508 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2412.g96508 ⟨trivial, a96507, trivial, trivial⟩

theorem a96509 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2412.g96509 ⟨trivial, trivial, trivial⟩

theorem a96510 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2412.g96510 ⟨trivial, a96509, trivial, trivial, trivial⟩

theorem a96511 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96511 ⟨trivial, a96510, trivial⟩

theorem a96512 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 70 Block2412.g96512 ⟨trivial, a96511, a96508, a96501, trivial, trivial, a96498, trivial⟩

theorem a96513 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2412.g96513 ⟨a96512, a96495, a96485, trivial, trivial, a96470, trivial⟩

theorem a96514 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2412.g96514 ⟨a96513, a96459, trivial, trivial, a96443, trivial⟩

theorem a96515 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2412.g96515 ⟨a96514, a96406, trivial⟩

theorem a96516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2412.g96516 ⟨trivial, trivial, trivial⟩

theorem a96517 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96517 ⟨trivial, trivial, trivial, trivial⟩

theorem a96518 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2412.g96518 ⟨trivial, a96517, trivial⟩

theorem a96519 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2412.g96519 ⟨trivial, trivial, trivial, trivial⟩

theorem a96520 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96520 ⟨trivial, a96519, trivial⟩

theorem a96521 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96521 ⟨trivial, a96520, trivial⟩

theorem a96522 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2413.g96522 ⟨trivial, a96521, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2413.g96523 ⟨a96522, a96518, trivial, trivial, a96516, trivial⟩

theorem a96524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2413.g96524 ⟨a96523, trivial, trivial⟩

theorem a96525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2413.g96525 ⟨trivial, trivial, trivial⟩

theorem a96526 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96526 ⟨trivial, a96525, trivial⟩

theorem a96527 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2413.g96527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2413.g96528 ⟨a96527, a96526, trivial, trivial⟩

theorem a96529 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2413.g96529 ⟨trivial, trivial, trivial, trivial⟩

theorem a96530 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96530 ⟨trivial, a96529, trivial⟩

theorem a96531 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2413.g96531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96532 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2413.g96532 ⟨a96531, trivial, trivial⟩

theorem a96533 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96533 ⟨trivial, a96532, trivial⟩

theorem a96534 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2413.g96534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96535 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2413.g96535 ⟨trivial, trivial, trivial, trivial⟩

theorem a96536 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96536 ⟨trivial, a96535, trivial⟩

theorem a96537 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2413.g96537 ⟨trivial, a96536, trivial, trivial, trivial, trivial, trivial, trivial, a96534, trivial⟩

theorem a96538 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2413.g96538 ⟨a96537, a96533, a96530, trivial, trivial, a96528, trivial⟩

theorem a96539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2413.g96539 ⟨a96538, a96524, trivial⟩

theorem a96540 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2413.g96540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96541 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2413.g96541 ⟨a96540, trivial, trivial⟩

theorem a96542 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2413.g96542 ⟨trivial, trivial, trivial, trivial⟩

theorem a96543 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96543 ⟨trivial, a96542, trivial⟩

theorem a96544 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2413.g96544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96545 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96545 ⟨trivial, a96544, trivial⟩

theorem a96546 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2413.g96546 ⟨trivial, a96545, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2413.g96547 ⟨a96546, a96543, trivial, trivial, trivial, a96541, trivial⟩

theorem a96548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2413.g96548 ⟨a96547, trivial, trivial⟩

theorem a96549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2413.g96549 ⟨trivial, trivial, trivial⟩

theorem a96550 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96550 ⟨trivial, a96549, trivial⟩

theorem a96551 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2413.g96551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2413.g96552 ⟨a96551, a96550, trivial, trivial⟩

theorem a96553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2413.g96553 ⟨trivial, trivial, trivial, trivial⟩

theorem a96554 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96554 ⟨trivial, a96553, trivial⟩

theorem a96555 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2413.g96555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96556 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2413.g96556 ⟨a96555, a96554, trivial, trivial⟩

theorem a96557 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2413.g96557 ⟨trivial, a96556, trivial⟩

theorem a96558 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2413.g96558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2413.g96559 ⟨a96558, a96557, trivial, trivial, trivial, a96552, trivial⟩

theorem a96560 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2414.g96560 ⟨a96559, a96548, trivial⟩

theorem a96561 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96561 ⟨trivial, a96560, trivial⟩

theorem a96562 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2414.g96562 ⟨trivial, trivial, trivial, trivial⟩

theorem a96563 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2414.g96563 ⟨a96562, a96561, trivial⟩

theorem a96564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2414.g96564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96565 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2414.g96565 ⟨a96564, trivial, trivial⟩

theorem a96566 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2414.g96566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2414.g96567 ⟨a96566, trivial, trivial⟩

theorem a96568 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96568 ⟨trivial, a96567, trivial⟩

theorem a96569 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2414.g96569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96570 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2414.g96570 ⟨a96569, a96568, a96565, trivial⟩

theorem a96571 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2414.g96571 ⟨trivial, trivial, trivial⟩

theorem a96572 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2414.g96572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96573 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2414.g96573 ⟨a96572, trivial, trivial⟩

theorem a96574 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96574 ⟨trivial, a96573, trivial⟩

theorem a96575 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2414.g96575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96576 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2414.g96576 ⟨a96575, a96574, trivial, trivial⟩

theorem a96577 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2414.g96577 ⟨trivial, trivial, trivial⟩

theorem a96578 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96578 ⟨trivial, a96577, trivial⟩

theorem a96579 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2414.g96579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2414.g96580 ⟨a96579, a96578, trivial, trivial⟩

theorem a96581 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96581 ⟨trivial, a96580, trivial⟩

theorem a96582 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2414.g96582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96583 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2414.g96583 ⟨a96582, a96581, a96576, trivial⟩

theorem a96584 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96584 ⟨trivial, a96583, trivial⟩

theorem a96585 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96585 ⟨trivial, a96584, trivial⟩

theorem a96586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2414.g96586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96587 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2414.g96587 ⟨a96586, trivial, trivial⟩

theorem a96588 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2414.g96588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96589 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2414.g96589 ⟨a96588, a96587, trivial⟩

theorem a96590 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2414.g96590 ⟨a96589, trivial⟩

theorem a96591 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2414.g96591 ⟨trivial, trivial, trivial, trivial⟩

theorem a96592 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96592 ⟨trivial, a96591, trivial⟩

theorem a96593 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2414.g96593 ⟨trivial, a96592, trivial, trivial, trivial⟩

theorem a96594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2414.g96594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96595 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2414.g96595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96596 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96596 ⟨trivial, a96595, trivial⟩

theorem a96597 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2414.g96597 ⟨trivial, a96596, trivial, a96594, trivial⟩

theorem a96598 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2414.g96598 ⟨a96597, trivial⟩

theorem a96599 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2414.g96599 ⟨trivial, a96598, trivial⟩

theorem a96600 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2415.g96600 ⟨trivial, trivial, trivial, trivial⟩

theorem a96601 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2415.g96601 ⟨a96600, trivial⟩

theorem a96602 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2415.g96602 ⟨trivial, a96601, a96599, trivial, trivial, trivial, a96593, trivial⟩

theorem a96603 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2415.g96603 ⟨a96602, a96590, a96585, a96571, trivial, trivial, a96570, trivial⟩

theorem a96604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2415.g96604 ⟨a96603, a96563, trivial, trivial, a96539, trivial⟩

theorem a96605 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2415.g96605 ⟨a96604, trivial, trivial⟩

theorem a96606 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2415.g96606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96607 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2415.g96607 ⟨a96606, trivial, trivial, trivial, trivial, trivial⟩

theorem a96608 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2415.g96608 ⟨a96607, trivial, trivial⟩

theorem a96609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2415.g96609 ⟨trivial, trivial, trivial, trivial⟩

theorem a96610 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2415.g96610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96611 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2415.g96611 ⟨a96610, trivial, trivial, trivial, trivial, a96609, trivial⟩

theorem a96612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2415.g96612 ⟨a96611, a96608, trivial⟩

theorem a96613 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96613 ⟨trivial, a96612, trivial⟩

theorem a96614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2415.g96614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96615 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2415.g96615 ⟨a96614, trivial, trivial⟩

theorem a96616 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2415.g96616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96617 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2415.g96617 ⟨a96616, trivial, a96615, trivial⟩

theorem a96618 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96618 ⟨trivial, a96617, trivial⟩

theorem a96619 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2415.g96619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96620 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block2415.g96620 ⟨a96619, a96618, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2415.g96621 ⟨a96620, a96613, trivial, trivial⟩

theorem a96622 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2415.g96622 ⟨trivial, trivial, trivial⟩

theorem a96623 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96623 ⟨trivial, a96622, trivial⟩

theorem a96624 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2415.g96624 ⟨trivial, a96623, trivial, trivial, trivial, trivial, trivial⟩

theorem a96625 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2415.g96625 ⟨a96624, trivial, trivial⟩

theorem a96626 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2415.g96626 ⟨a96625, trivial⟩

theorem a96627 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2415.g96627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96628 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2415.g96628 ⟨a96627, trivial, trivial, trivial⟩

theorem a96629 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96629 ⟨trivial, a96628, trivial⟩

theorem a96630 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2415.g96630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96631 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2415.g96631 ⟨a96630, a96629, trivial, trivial, trivial⟩

theorem a96632 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2415.g96632 ⟨trivial, trivial, trivial, trivial⟩

theorem a96633 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96633 ⟨trivial, a96632, trivial⟩

theorem a96634 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2415.g96634 ⟨trivial, a96633, trivial, trivial, trivial⟩

theorem a96635 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96635 ⟨trivial, a96634, trivial⟩

theorem a96636 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96636 ⟨trivial, a96635, trivial⟩

theorem a96637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2415.g96637 ⟨trivial, trivial, trivial⟩

theorem a96638 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2415.g96638 ⟨trivial, a96637, trivial⟩

theorem a96639 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2415.g96639 ⟨trivial, a96638, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
