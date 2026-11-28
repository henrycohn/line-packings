module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0964
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0965
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0966
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0967
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0240

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a38560 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38560 ⟨trivial, a38559, trivial⟩

theorem a38561 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0964.g38561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38562 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0964.g38562 ⟨a38561, a38560, trivial⟩

theorem a38563 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38563 ⟨trivial, a38562, trivial⟩

theorem a38564 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0964.g38564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38565 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0964.g38565 ⟨trivial, trivial, trivial, trivial⟩

theorem a38566 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38566 ⟨trivial, a38565, trivial⟩

theorem a38567 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block0964.g38567 ⟨trivial, a38566, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a38564, trivial⟩

theorem a38568 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0964.g38568 ⟨a38567, a38563, a38556, trivial, trivial, a38552, trivial⟩

theorem a38569 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0964.g38569 ⟨a38568, trivial, trivial⟩

theorem a38570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0964.g38570 ⟨trivial, trivial, trivial, trivial⟩

theorem a38571 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0964.g38571 ⟨trivial, trivial, trivial⟩

theorem a38572 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0964.g38572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38573 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0964.g38573 ⟨a38572, a38571, trivial⟩

theorem a38574 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38574 ⟨trivial, a38573, trivial⟩

theorem a38575 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0964.g38575 ⟨trivial, trivial, trivial, trivial⟩

theorem a38576 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38576 ⟨trivial, a38575, trivial⟩

theorem a38577 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0964.g38577 ⟨trivial, a38576, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38578 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0964.g38578 ⟨a38577, a38574, trivial, trivial, trivial, a38570, trivial⟩

theorem a38579 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0964.g38579 ⟨a38578, trivial, trivial⟩

theorem a38580 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38580 ⟨trivial, a38579, trivial⟩

theorem a38581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0964.g38581 ⟨trivial, trivial, trivial⟩

theorem a38582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38582 ⟨trivial, a38581, trivial⟩

theorem a38583 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38583 ⟨trivial, a38582, trivial⟩

theorem a38584 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0964.g38584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0964.g38585 ⟨a38584, a38583, trivial⟩

theorem a38586 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38586 ⟨trivial, a38585, trivial⟩

theorem a38587 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0964.g38587 ⟨trivial, trivial, trivial, trivial⟩

theorem a38588 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38588 ⟨trivial, a38587, trivial⟩

theorem a38589 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0964.g38589 ⟨trivial, a38588, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38590 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0964.g38590 ⟨a38589, a38586, trivial, trivial⟩

theorem a38591 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0964.g38591 ⟨trivial, trivial, trivial⟩

theorem a38592 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0964.g38592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38593 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0964.g38593 ⟨a38592, trivial, a38591, trivial⟩

theorem a38594 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38594 ⟨trivial, a38593, trivial⟩

theorem a38595 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0964.g38595 ⟨trivial, trivial, trivial⟩

theorem a38596 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0964.g38596 ⟨trivial, a38595, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38597 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0964.g38597 ⟨a38596, a38594, trivial, trivial, trivial⟩

theorem a38598 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38598 ⟨trivial, a38597, trivial⟩

theorem a38599 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0964.g38599 ⟨trivial, a38598, trivial⟩

theorem a38600 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0965.g38600 ⟨trivial, trivial, trivial⟩

theorem a38601 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0965.g38601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0965.g38602 ⟨a38601, a38600, trivial⟩

theorem a38603 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38603 ⟨trivial, a38602, trivial⟩

theorem a38604 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0965.g38604 ⟨trivial, trivial, trivial, trivial⟩

theorem a38605 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38605 ⟨trivial, a38604, trivial⟩

theorem a38606 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0965.g38606 ⟨trivial, a38605, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38607 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0965.g38607 ⟨a38606, a38603, trivial, trivial⟩

theorem a38608 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38608 ⟨trivial, a38607, trivial⟩

theorem a38609 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0965.g38609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38610 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0965.g38610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38611 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38611 ⟨trivial, a38610, trivial⟩

theorem a38612 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0965.g38612 ⟨trivial, a38611, trivial, trivial, trivial, trivial⟩

theorem a38613 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0965.g38613 ⟨a38612, trivial⟩

theorem a38614 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38614 ⟨trivial, a38613, trivial⟩

theorem a38615 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block0965.g38615 ⟨trivial, trivial, a38614, trivial, trivial, trivial, a38609, trivial⟩

theorem a38616 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0965.g38616 ⟨a38615, a38608, a38599, trivial, trivial, a38590, trivial⟩

theorem a38617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0965.g38617 ⟨a38616, a38580, trivial, trivial, a38569, trivial⟩

theorem a38618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0965.g38618 ⟨a38617, a38548, trivial⟩

theorem a38619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0965.g38619 ⟨trivial, trivial, trivial⟩

theorem a38620 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0965.g38620 ⟨trivial, trivial, trivial⟩

theorem a38621 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0965.g38621 ⟨trivial, a38620, trivial, trivial⟩

theorem a38622 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38622 ⟨trivial, a38621, trivial⟩

theorem a38623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0965.g38623 ⟨trivial, trivial, trivial, trivial⟩

theorem a38624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38624 ⟨trivial, a38623, trivial⟩

theorem a38625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38625 ⟨trivial, a38624, trivial⟩

theorem a38626 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38626 ⟨trivial, a38625, trivial⟩

theorem a38627 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0965.g38627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38628 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0965.g38628 ⟨a38627, a38626, trivial⟩

theorem a38629 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38629 ⟨trivial, a38628, trivial⟩

theorem a38630 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0965.g38630 ⟨trivial, trivial, trivial, trivial⟩

theorem a38631 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38631 ⟨trivial, a38630, trivial⟩

theorem a38632 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0965.g38632 ⟨trivial, a38631, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0965.g38633 ⟨a38632, a38629, a38622, trivial, trivial, a38619, trivial⟩

theorem a38634 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0965.g38634 ⟨a38633, trivial, trivial⟩

theorem a38635 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0965.g38635 ⟨trivial, trivial, trivial⟩

theorem a38636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0965.g38636 ⟨trivial, a38635, trivial⟩

theorem a38637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0965.g38637 ⟨trivial, trivial, a38636, trivial⟩

theorem a38638 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0965.g38638 ⟨trivial, trivial, trivial⟩

theorem a38639 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0965.g38639 ⟨trivial, a38638, trivial, trivial⟩

theorem a38640 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38640 ⟨trivial, a38639, trivial⟩

theorem a38641 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0966.g38641 ⟨trivial, trivial, trivial⟩

theorem a38642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38642 ⟨trivial, a38641, trivial⟩

theorem a38643 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38643 ⟨trivial, a38642, trivial⟩

theorem a38644 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0966.g38644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38645 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0966.g38645 ⟨a38644, a38643, trivial⟩

theorem a38646 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38646 ⟨trivial, a38645, trivial⟩

theorem a38647 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0966.g38647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38648 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0966.g38648 ⟨trivial, trivial, trivial, trivial⟩

theorem a38649 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38649 ⟨trivial, a38648, trivial⟩

theorem a38650 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block0966.g38650 ⟨trivial, a38649, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a38647, trivial⟩

theorem a38651 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0966.g38651 ⟨a38650, a38646, a38640, trivial, trivial, a38637, trivial⟩

theorem a38652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0966.g38652 ⟨a38651, trivial, trivial⟩

theorem a38653 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38653 ⟨trivial, a38652, trivial⟩

theorem a38654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0966.g38654 ⟨trivial, trivial, trivial⟩

theorem a38655 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38655 ⟨trivial, a38654, trivial⟩

theorem a38656 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0966.g38656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38657 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0966.g38657 ⟨a38656, a38655, trivial, trivial⟩

theorem a38658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0966.g38658 ⟨trivial, trivial, trivial⟩

theorem a38659 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38659 ⟨trivial, a38658, trivial⟩

theorem a38660 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0966.g38660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38661 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0966.g38661 ⟨a38660, a38659, trivial, trivial⟩

theorem a38662 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38662 ⟨trivial, a38661, trivial⟩

theorem a38663 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0966.g38663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38664 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0966.g38664 ⟨a38663, a38662, trivial, trivial, trivial, trivial, a38657, trivial⟩

theorem a38665 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0966.g38665 ⟨a38664, a38653, a38634, trivial⟩

theorem a38666 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0966.g38666 ⟨trivial, trivial, trivial⟩

theorem a38667 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0966.g38667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38668 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0966.g38668 ⟨a38667, a38666, trivial⟩

theorem a38669 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38669 ⟨trivial, a38668, trivial⟩

theorem a38670 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0966.g38670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38671 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0966.g38671 ⟨a38670, a38669, trivial, trivial, trivial, trivial, trivial⟩

theorem a38672 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0966.g38672 ⟨a38671, trivial, trivial⟩

theorem a38673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0966.g38673 ⟨trivial, trivial, trivial, trivial⟩

theorem a38674 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0966.g38674 ⟨trivial, trivial, trivial⟩

theorem a38675 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38675 ⟨trivial, a38674, trivial⟩

theorem a38676 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38676 ⟨trivial, a38675, trivial⟩

theorem a38677 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0966.g38677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38678 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0966.g38678 ⟨a38677, trivial, trivial⟩

theorem a38679 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0966.g38679 ⟨trivial, a38678, trivial⟩

theorem a38680 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0967.g38680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38681 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0967.g38681 ⟨a38680, a38679, a38676, trivial, trivial, a38673, trivial⟩

theorem a38682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0967.g38682 ⟨a38681, trivial, trivial⟩

theorem a38683 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38683 ⟨trivial, a38682, trivial⟩

theorem a38684 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0967.g38684 ⟨trivial, trivial, trivial, trivial⟩

theorem a38685 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0967.g38685 ⟨trivial, trivial, trivial, trivial⟩

theorem a38686 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38686 ⟨trivial, a38685, trivial⟩

theorem a38687 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0967.g38687 ⟨trivial, a38686, trivial, trivial, trivial, a38684, trivial⟩

theorem a38688 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0967.g38688 ⟨a38687, a38683, a38672, trivial⟩

theorem a38689 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38689 ⟨trivial, a38688, trivial⟩

theorem a38690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0967.g38690 ⟨trivial, trivial, trivial⟩

theorem a38691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38691 ⟨trivial, a38690, trivial⟩

theorem a38692 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38692 ⟨trivial, a38691, trivial⟩

theorem a38693 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0967.g38693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0967.g38694 ⟨a38693, a38692, trivial⟩

theorem a38695 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38695 ⟨trivial, a38694, trivial⟩

theorem a38696 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0967.g38696 ⟨trivial, trivial, trivial, trivial⟩

theorem a38697 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38697 ⟨trivial, a38696, trivial⟩

theorem a38698 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0967.g38698 ⟨trivial, a38697, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38699 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0967.g38699 ⟨a38698, a38695, trivial, trivial⟩

theorem a38700 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0967.g38700 ⟨trivial, trivial, trivial⟩

theorem a38701 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38701 ⟨trivial, a38700, trivial⟩

theorem a38702 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38702 ⟨trivial, a38701, trivial⟩

theorem a38703 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0967.g38703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0967.g38704 ⟨a38703, a38702, trivial⟩

theorem a38705 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38705 ⟨trivial, a38704, trivial⟩

theorem a38706 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0967.g38706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0967.g38707 ⟨a38706, a38705, trivial, trivial⟩

theorem a38708 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38708 ⟨trivial, a38707, trivial⟩

theorem a38709 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0967.g38709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38710 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0967.g38710 ⟨a38709, a38708, trivial, a38699, trivial⟩

theorem a38711 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0967.g38711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38712 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0967.g38712 ⟨a38711, trivial, trivial⟩

theorem a38713 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38713 ⟨trivial, a38712, trivial⟩

theorem a38714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0967.g38714 ⟨trivial, a38713, trivial, trivial, trivial⟩

theorem a38715 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0967.g38715 ⟨trivial, trivial, trivial⟩

theorem a38716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38716 ⟨trivial, a38715, trivial⟩

theorem a38717 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0967.g38717 ⟨trivial, a38716, trivial⟩

theorem a38718 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0967.g38718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38719 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0967.g38719 ⟨a38718, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
