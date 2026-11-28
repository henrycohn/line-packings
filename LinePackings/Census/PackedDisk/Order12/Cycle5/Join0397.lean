module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1588
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1589
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1590
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1591
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0396

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a63520 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1588.g63520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63521 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1588.g63521 ⟨a63520, trivial, a63519, trivial⟩

theorem a63522 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63522 ⟨trivial, a63521, trivial⟩

theorem a63523 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1588.g63523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63524 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63524 ⟨trivial, a63523, trivial⟩

theorem a63525 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 767 Block1588.g63525 ⟨trivial, a63524, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63526 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 54 Block1588.g63526 ⟨a63525, a63522, trivial, trivial, a63514, trivial, trivial, a63513, trivial⟩

theorem a63527 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1588.g63527 ⟨a63526, a63511, trivial, trivial⟩

theorem a63528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1588.g63528 ⟨trivial, trivial, trivial⟩

theorem a63529 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1588.g63529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1588.g63530 ⟨a63529, trivial, trivial, trivial, trivial⟩

theorem a63531 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1588.g63531 ⟨a63530, a63528, trivial⟩

theorem a63532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1588.g63532 ⟨trivial, trivial, trivial, trivial⟩

theorem a63533 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1588.g63533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63534 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1588.g63534 ⟨a63533, trivial, trivial, trivial, a63532, trivial⟩

theorem a63535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1588.g63535 ⟨a63534, a63531, trivial⟩

theorem a63536 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63536 ⟨trivial, a63535, trivial⟩

theorem a63537 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1588.g63537 ⟨trivial, trivial, trivial⟩

theorem a63538 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1588.g63538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63539 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1588.g63539 ⟨a63538, trivial, a63537, trivial⟩

theorem a63540 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63540 ⟨trivial, a63539, trivial⟩

theorem a63541 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1588.g63541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63542 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1588.g63542 ⟨a63541, a63540, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63543 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1588.g63543 ⟨a63542, a63536, trivial, trivial⟩

theorem a63544 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63544 ⟨trivial, a63543, trivial⟩

theorem a63545 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1588.g63545 ⟨trivial, trivial, trivial⟩

theorem a63546 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1588.g63546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1588.g63547 ⟨a63546, trivial, a63545, trivial⟩

theorem a63548 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63548 ⟨trivial, a63547, trivial⟩

theorem a63549 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1588.g63549 ⟨trivial, trivial, trivial⟩

theorem a63550 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1588.g63550 ⟨trivial, a63549, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63551 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1588.g63551 ⟨a63550, a63548, trivial, trivial, trivial⟩

theorem a63552 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1588.g63552 ⟨trivial, trivial, trivial, trivial⟩

theorem a63553 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63553 ⟨trivial, a63552, trivial⟩

theorem a63554 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1588.g63554 ⟨trivial, a63553, trivial, trivial, trivial⟩

theorem a63555 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63555 ⟨trivial, a63554, trivial⟩

theorem a63556 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63556 ⟨trivial, a63555, trivial⟩

theorem a63557 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1588.g63557 ⟨trivial, trivial, trivial⟩

theorem a63558 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1588.g63558 ⟨trivial, trivial, a63557, trivial⟩

theorem a63559 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1588.g63559 ⟨trivial, a63558, trivial⟩

theorem a63560 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1589.g63560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63561 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1589.g63561 ⟨a63560, a63559, trivial, trivial, trivial⟩

theorem a63562 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63562 ⟨trivial, a63561, trivial⟩

theorem a63563 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1589.g63563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63564 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1589.g63564 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63565 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63565 ⟨trivial, a63564, trivial⟩

theorem a63566 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63566 ⟨trivial, a63565, trivial⟩

theorem a63567 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 222 Block1589.g63567 ⟨trivial, trivial, a63566, trivial, trivial, trivial, trivial, a63563, trivial⟩

theorem a63568 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1589.g63568 ⟨a63567, a63562, a63556, trivial, trivial, trivial, a63551, trivial⟩

theorem a63569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1589.g63569 ⟨a63568, a63544, trivial, trivial, a63527, trivial⟩

theorem a63570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1589.g63570 ⟨a63569, a63495, trivial⟩

theorem a63571 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1589.g63571 ⟨trivial, trivial, trivial⟩

theorem a63572 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1589.g63572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1589.g63573 ⟨a63572, trivial, trivial, trivial, trivial, a63571, trivial⟩

theorem a63574 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1589.g63574 ⟨a63573, trivial, trivial⟩

theorem a63575 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1589.g63575 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63576 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1589.g63576 ⟨a63575, a63574, trivial⟩

theorem a63577 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63577 ⟨trivial, a63576, trivial⟩

theorem a63578 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1589.g63578 ⟨a63577, a63570, trivial⟩

theorem a63579 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1589.g63579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63580 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1589.g63580 ⟨a63579, trivial⟩

theorem a63581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1589.g63581 ⟨trivial, a63580, trivial, trivial, trivial⟩

theorem a63582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1589.g63582 ⟨trivial, trivial, a63581, trivial⟩

theorem a63583 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1589.g63583 ⟨trivial, trivial, trivial⟩

theorem a63584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1589.g63584 ⟨trivial, a63583, a63582, trivial⟩

theorem a63585 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63585 ⟨trivial, a63584, trivial⟩

theorem a63586 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63586 ⟨trivial, a63585, trivial⟩

theorem a63587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1589.g63587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1589.g63588 ⟨a63587, a63586, trivial⟩

theorem a63589 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1589.g63589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63590 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1589.g63590 ⟨trivial, trivial, trivial, a63589, trivial⟩

theorem a63591 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1589.g63591 ⟨trivial, trivial, trivial⟩

theorem a63592 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63592 ⟨trivial, a63591, trivial⟩

theorem a63593 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1589.g63593 ⟨trivial, a63592, trivial⟩

theorem a63594 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1589.g63594 ⟨trivial, a63593, trivial, trivial, trivial⟩

theorem a63595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1589.g63595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1589.g63596 ⟨trivial, trivial, a63595, trivial⟩

theorem a63597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1589.g63597 ⟨trivial, trivial, a63596, trivial⟩

theorem a63598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1589.g63598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63599 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1589.g63599 ⟨a63598, a63597, trivial⟩

theorem a63600 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63600 ⟨trivial, a63599, trivial⟩

theorem a63601 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1590.g63601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63602 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1590.g63602 ⟨a63601, a63600, trivial⟩

theorem a63603 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63603 ⟨trivial, a63602, trivial⟩

theorem a63604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1590.g63604 ⟨trivial, trivial, trivial, trivial⟩

theorem a63605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63605 ⟨trivial, a63604, trivial⟩

theorem a63606 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63606 ⟨trivial, a63605, trivial⟩

theorem a63607 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1590.g63607 ⟨trivial, trivial, a63606, trivial⟩

theorem a63608 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1590.g63608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63609 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1590.g63609 ⟨trivial, trivial, trivial, a63608, trivial⟩

theorem a63610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1590.g63610 ⟨trivial, trivial, trivial⟩

theorem a63611 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63611 ⟨trivial, a63610, trivial⟩

theorem a63612 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1590.g63612 ⟨trivial, trivial, a63611, trivial⟩

theorem a63613 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63613 ⟨trivial, a63612, trivial⟩

theorem a63614 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1590.g63614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63615 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 110 Block1590.g63615 ⟨a63614, a63613, trivial, trivial, a63609, trivial, trivial, trivial, a63607, trivial⟩

theorem a63616 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1590.g63616 ⟨a63615, a63603, a63594, a63590, trivial, trivial, a63588, trivial⟩

theorem a63617 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1590.g63617 ⟨a63616, trivial, trivial⟩

theorem a63618 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1590.g63618 ⟨trivial, trivial, trivial, trivial⟩

theorem a63619 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1590.g63619 ⟨trivial, trivial, trivial⟩

theorem a63620 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63620 ⟨trivial, a63619, trivial⟩

theorem a63621 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1590.g63621 ⟨trivial, a63620, trivial, trivial⟩

theorem a63622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1590.g63622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1590.g63623 ⟨a63622, trivial, trivial⟩

theorem a63624 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63624 ⟨trivial, a63623, trivial⟩

theorem a63625 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63625 ⟨trivial, a63624, trivial⟩

theorem a63626 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63626 ⟨trivial, a63625, trivial⟩

theorem a63627 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1590.g63627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63628 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 7 Block1590.g63628 ⟨a63627, a63626, a63621, a63618, trivial, trivial, trivial, trivial⟩

theorem a63629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1590.g63629 ⟨a63628, trivial, trivial⟩

theorem a63630 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63630 ⟨trivial, a63629, trivial⟩

theorem a63631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1590.g63631 ⟨trivial, trivial, trivial, trivial⟩

theorem a63632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63632 ⟨trivial, a63631, trivial⟩

theorem a63633 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63633 ⟨trivial, a63632, trivial⟩

theorem a63634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63634 ⟨trivial, a63633, trivial⟩

theorem a63635 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63635 ⟨trivial, a63634, trivial⟩

theorem a63636 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1590.g63636 ⟨trivial, trivial, trivial⟩

theorem a63637 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1590.g63637 ⟨trivial, trivial, a63636, trivial⟩

theorem a63638 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1590.g63638 ⟨trivial, a63637, trivial⟩

theorem a63639 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1590.g63639 ⟨trivial, a63638, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1591.g63640 ⟨a63639, a63635, trivial, trivial⟩

theorem a63641 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1591.g63641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1591.g63642 ⟨trivial, trivial, trivial⟩

theorem a63643 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63643 ⟨trivial, a63642, trivial⟩

theorem a63644 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63644 ⟨trivial, a63643, trivial⟩

theorem a63645 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63645 ⟨trivial, a63644, trivial⟩

theorem a63646 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1591.g63646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63647 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1591.g63647 ⟨a63646, a63645, trivial, trivial⟩

theorem a63648 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63648 ⟨trivial, a63647, trivial⟩

theorem a63649 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1591.g63649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63650 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1591.g63650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63649, trivial⟩

theorem a63651 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1591.g63651 ⟨a63650, a63648, trivial, a63641, trivial, trivial, a63640, trivial⟩

theorem a63652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1591.g63652 ⟨a63651, a63630, a63617, trivial⟩

theorem a63653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1591.g63653 ⟨trivial, trivial, trivial⟩

theorem a63654 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63654 ⟨trivial, a63653, trivial⟩

theorem a63655 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1591.g63655 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63656 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1591.g63656 ⟨a63655, trivial, trivial, trivial, trivial, trivial⟩

theorem a63657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1591.g63657 ⟨a63656, a63654, trivial⟩

theorem a63658 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63658 ⟨trivial, a63657, trivial⟩

theorem a63659 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1591.g63659 ⟨trivial, trivial, trivial⟩

theorem a63660 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1591.g63660 ⟨trivial, trivial, trivial, trivial⟩

theorem a63661 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63661 ⟨trivial, a63660, trivial⟩

theorem a63662 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1591.g63662 ⟨trivial, a63661, trivial, trivial, trivial, a63659, trivial⟩

theorem a63663 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1591.g63663 ⟨a63662, a63658, trivial, trivial⟩

theorem a63664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1591.g63664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63665 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1591.g63665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63666 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63666 ⟨trivial, a63665, trivial⟩

theorem a63667 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1591.g63667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63668 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1591.g63668 ⟨a63667, a63666, trivial, trivial, a63664, trivial⟩

theorem a63669 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1591.g63669 ⟨a63668, a63663, trivial⟩

theorem a63670 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1591.g63670 ⟨trivial, trivial, trivial⟩

theorem a63671 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63671 ⟨trivial, a63670, trivial⟩

theorem a63672 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1591.g63672 ⟨a63671, trivial⟩

theorem a63673 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1591.g63673 ⟨trivial, trivial, trivial⟩

theorem a63674 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1591.g63674 ⟨trivial, trivial, trivial⟩

theorem a63675 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1591.g63675 ⟨trivial, a63674, trivial⟩

theorem a63676 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1591.g63676 ⟨trivial, a63675, a63673, trivial⟩

theorem a63677 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1591.g63677 ⟨a63676, a63672, a63669, trivial⟩

theorem a63678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1591.g63678 ⟨trivial, trivial, trivial, trivial⟩

theorem a63679 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1591.g63679 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
