module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1788
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1789
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1790
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1791
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0446

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a71520 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block1788.g71520 ⟨trivial, trivial, a71519, trivial, trivial, trivial, trivial, a71516, trivial⟩

theorem a71521 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1788.g71521 ⟨a71520, a71515, trivial, trivial, a71510, trivial⟩

theorem a71522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1788.g71522 ⟨a71521, a71509, trivial⟩

theorem a71523 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71523 ⟨trivial, a71522, trivial⟩

theorem a71524 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1788.g71524 ⟨trivial, trivial, trivial⟩

theorem a71525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1788.g71525 ⟨trivial, trivial, trivial⟩

theorem a71526 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71526 ⟨trivial, a71525, trivial⟩

theorem a71527 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1788.g71527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1788.g71528 ⟨a71527, a71526, a71524, trivial⟩

theorem a71529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1788.g71529 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71530 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1788.g71530 ⟨a71529, trivial, trivial⟩

theorem a71531 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1788.g71531 ⟨trivial, trivial, a71530, trivial⟩

theorem a71532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1788.g71532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71533 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1788.g71533 ⟨a71532, trivial, trivial⟩

theorem a71534 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1788.g71534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1788.g71535 ⟨a71534, trivial, a71533, trivial⟩

theorem a71536 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71536 ⟨trivial, a71535, trivial⟩

theorem a71537 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1788.g71537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71538 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71538 ⟨trivial, a71537, trivial⟩

theorem a71539 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1788.g71539 ⟨trivial, a71538, trivial, trivial, trivial, trivial, trivial⟩

theorem a71540 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1788.g71540 ⟨a71539, a71536, a71531, trivial⟩

theorem a71541 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71541 ⟨trivial, a71540, trivial⟩

theorem a71542 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1788.g71542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71543 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71543 ⟨trivial, a71542, trivial⟩

theorem a71544 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1788.g71544 ⟨trivial, a71543, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71545 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1788.g71545 ⟨a71544, a71541, trivial, trivial, trivial, a71528, trivial⟩

theorem a71546 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1788.g71546 ⟨a71545, a71523, a71496, trivial⟩

theorem a71547 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1788.g71547 ⟨trivial, trivial, trivial, trivial⟩

theorem a71548 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71548 ⟨trivial, a71547, trivial⟩

theorem a71549 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1788.g71549 ⟨a71548, a71546, trivial⟩

theorem a71550 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1788.g71550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1788.g71551 ⟨a71550, trivial, trivial⟩

theorem a71552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71552 ⟨trivial, a71551, trivial⟩

theorem a71553 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71553 ⟨trivial, a71552, trivial⟩

theorem a71554 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1788.g71554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71555 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1788.g71555 ⟨a71554, a71553, trivial, trivial⟩

theorem a71556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1788.g71556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1788.g71557 ⟨a71556, trivial, trivial⟩

theorem a71558 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1788.g71558 ⟨trivial, a71557, trivial⟩

theorem a71559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1788.g71559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71560 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1789.g71560 ⟨a71559, trivial, trivial⟩

theorem a71561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71561 ⟨trivial, a71560, trivial⟩

theorem a71562 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71562 ⟨trivial, a71561, trivial⟩

theorem a71563 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1789.g71563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71564 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1789.g71564 ⟨a71563, a71562, a71558, trivial⟩

theorem a71565 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71565 ⟨trivial, a71564, trivial⟩

theorem a71566 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1789.g71566 ⟨trivial, trivial, trivial⟩

theorem a71567 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1789.g71567 ⟨trivial, a71566, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71568 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1789.g71568 ⟨a71567, a71565, trivial, a71555, trivial⟩

theorem a71569 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1789.g71569 ⟨trivial, trivial, trivial, trivial⟩

theorem a71570 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71570 ⟨trivial, a71569, trivial⟩

theorem a71571 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1789.g71571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71572 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1789.g71572 ⟨a71571, a71570, trivial, trivial⟩

theorem a71573 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71573 ⟨trivial, a71572, trivial⟩

theorem a71574 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1789.g71574 ⟨a71573, trivial⟩

theorem a71575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1789.g71575 ⟨trivial, trivial, trivial, trivial⟩

theorem a71576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71576 ⟨trivial, a71575, trivial⟩

theorem a71577 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1789.g71577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71578 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1789.g71578 ⟨a71577, a71576, trivial, trivial⟩

theorem a71579 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1789.g71579 ⟨a71578, trivial⟩

theorem a71580 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1789.g71580 ⟨a71579, trivial⟩

theorem a71581 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1789.g71581 ⟨trivial, a71580, a71574, trivial⟩

theorem a71582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1789.g71582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71583 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1789.g71583 ⟨a71582, trivial, trivial⟩

theorem a71584 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71584 ⟨trivial, a71583, trivial⟩

theorem a71585 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71585 ⟨trivial, a71584, trivial⟩

theorem a71586 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1789.g71586 ⟨trivial, a71585, trivial, trivial, trivial⟩

theorem a71587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1789.g71587 ⟨trivial, trivial, trivial⟩

theorem a71588 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71588 ⟨trivial, a71587, trivial⟩

theorem a71589 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1789.g71589 ⟨trivial, a71588, trivial, trivial, trivial⟩

theorem a71590 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1789.g71590 ⟨trivial, a71589, trivial⟩

theorem a71591 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1789.g71591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71592 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1789.g71592 ⟨a71591, a71590, a71586, trivial⟩

theorem a71593 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1789.g71593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1789.g71594 ⟨a71593, trivial, trivial, trivial⟩

theorem a71595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1789.g71595 ⟨trivial, trivial, trivial, trivial⟩

theorem a71596 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1789.g71596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71597 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1789.g71597 ⟨a71596, trivial, trivial, trivial⟩

theorem a71598 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1789.g71598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1789.g71599 ⟨a71598, trivial, trivial, trivial⟩

theorem a71600 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71601 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71601 ⟨a71600, trivial, trivial, trivial⟩

theorem a71602 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71602 ⟨trivial, a71601, trivial⟩

theorem a71603 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1790.g71603 ⟨trivial, a71602, a71599, trivial⟩

theorem a71604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1790.g71604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71605 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1790.g71605 ⟨trivial, trivial, trivial, trivial⟩

theorem a71606 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block1790.g71606 ⟨trivial, trivial, a71605, trivial, trivial, trivial, a71604, trivial⟩

theorem a71607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1790.g71607 ⟨a71606, a71603, a71597, trivial⟩

theorem a71608 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71608 ⟨trivial, a71607, trivial⟩

theorem a71609 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1790.g71609 ⟨trivial, trivial, trivial, trivial⟩

theorem a71610 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1790.g71610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71611 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71611 ⟨trivial, a71610, trivial⟩

theorem a71612 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1790.g71612 ⟨trivial, a71611, trivial, trivial, trivial, trivial, a71609, trivial⟩

theorem a71613 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1790.g71613 ⟨a71612, a71608, a71595, a71594, trivial⟩

theorem a71614 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71615 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71615 ⟨a71614, trivial, trivial, trivial⟩

theorem a71616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71616 ⟨trivial, a71615, trivial⟩

theorem a71617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71617 ⟨trivial, a71616, trivial⟩

theorem a71618 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1790.g71618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71619 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1790.g71619 ⟨a71618, a71617, trivial, trivial⟩

theorem a71620 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71621 ⟨a71620, trivial, trivial, trivial⟩

theorem a71622 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71623 ⟨a71622, trivial, trivial, trivial⟩

theorem a71624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71624 ⟨trivial, a71623, trivial⟩

theorem a71625 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1790.g71625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71626 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1790.g71626 ⟨trivial, trivial, trivial, trivial, trivial, a71625, trivial⟩

theorem a71627 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1790.g71627 ⟨a71626, a71624, a71621, trivial⟩

theorem a71628 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71628 ⟨trivial, a71627, trivial⟩

theorem a71629 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71629 ⟨trivial, a71628, trivial⟩

theorem a71630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71631 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71631 ⟨a71630, trivial, trivial, trivial⟩

theorem a71632 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71633 ⟨a71632, trivial, trivial, trivial⟩

theorem a71634 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1790.g71634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71635 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1790.g71635 ⟨a71634, trivial, trivial, trivial⟩

theorem a71636 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1790.g71636 ⟨trivial, a71635, trivial⟩

theorem a71637 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1790.g71637 ⟨trivial, a71636, a71633, trivial⟩

theorem a71638 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1790.g71638 ⟨trivial, trivial, trivial, trivial⟩

theorem a71639 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1790.g71639 ⟨trivial, trivial, a71638, trivial, trivial, trivial, trivial, trivial⟩

theorem a71640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1791.g71640 ⟨a71639, a71637, a71631, trivial⟩

theorem a71641 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71641 ⟨trivial, a71640, trivial⟩

theorem a71642 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71643 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71644 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71644 ⟨trivial, a71643, trivial⟩

theorem a71645 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71645 ⟨trivial, a71644, trivial⟩

theorem a71646 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71646 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71647 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71647 ⟨trivial, a71646, trivial⟩

theorem a71648 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block1791.g71648 ⟨trivial, a71647, a71645, trivial, trivial, trivial, a71642, trivial⟩

theorem a71649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1791.g71649 ⟨a71648, a71641, a71629, a71619, trivial⟩

theorem a71650 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71651 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71651 ⟨trivial, a71650, trivial⟩

theorem a71652 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1791.g71652 ⟨a71651, a71649, trivial⟩

theorem a71653 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71654 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71655 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1791.g71655 ⟨trivial, trivial, trivial, trivial⟩

theorem a71656 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71656 ⟨trivial, a71655, trivial⟩

theorem a71657 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 17 Block1791.g71657 ⟨trivial, a71656, a71654, a71653, trivial, trivial⟩

theorem a71658 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71658 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71659 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71659 ⟨trivial, a71658, trivial⟩

theorem a71660 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1791.g71660 ⟨trivial, a71659, trivial, trivial, trivial, trivial⟩

theorem a71661 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71661 ⟨trivial, a71660, trivial⟩

theorem a71662 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1791.g71662 ⟨trivial, a71661, trivial, trivial, trivial, a71657, trivial⟩

theorem a71663 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1791.g71663 ⟨a71662, a71652, a71613, trivial⟩

theorem a71664 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1791.g71664 ⟨a71663, trivial⟩

theorem a71665 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1791.g71665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71666 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71666 ⟨trivial, a71665, trivial⟩

theorem a71667 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1791.g71667 ⟨trivial, a71666, trivial, trivial⟩

theorem a71668 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1791.g71668 ⟨a71667, trivial⟩

theorem a71669 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1791.g71669 ⟨a71668, a71664, a71592, trivial⟩

theorem a71670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1791.g71670 ⟨trivial, trivial, trivial⟩

theorem a71671 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1791.g71671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71672 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1791.g71672 ⟨a71671, trivial, trivial⟩

theorem a71673 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1791.g71673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1791.g71674 ⟨a71673, a71672, trivial⟩

theorem a71675 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71675 ⟨trivial, a71674, trivial⟩

theorem a71676 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1791.g71676 ⟨trivial, trivial, trivial, trivial⟩

theorem a71677 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1791.g71677 ⟨trivial, a71676, trivial⟩

theorem a71678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1791.g71678 ⟨trivial, a71677, trivial, trivial, trivial, trivial, trivial⟩

theorem a71679 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1791.g71679 ⟨a71678, a71675, a71670, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
