module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1640
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1641
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1642
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1643
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0409

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a65600 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1640.g65600 ⟨a65599, a65597, trivial⟩

theorem a65601 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1640.g65601 ⟨trivial, trivial, trivial, trivial⟩

theorem a65602 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1640.g65602 ⟨trivial, trivial, trivial, trivial, a65601, trivial⟩

theorem a65603 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1640.g65603 ⟨a65602, a65600, trivial⟩

theorem a65604 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65604 ⟨trivial, a65603, trivial⟩

theorem a65605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1640.g65605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65606 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65606 ⟨trivial, a65605, trivial⟩

theorem a65607 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1640.g65607 ⟨trivial, trivial, a65606, trivial⟩

theorem a65608 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1640.g65608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65609 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1640.g65609 ⟨trivial, trivial, a65608, trivial⟩

theorem a65610 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1640.g65610 ⟨trivial, trivial, a65609, trivial⟩

theorem a65611 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65611 ⟨trivial, a65610, trivial⟩

theorem a65612 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1640.g65612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65613 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1640.g65613 ⟨a65612, a65611, trivial, trivial, trivial, trivial, trivial, a65607, trivial⟩

theorem a65614 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1640.g65614 ⟨a65613, a65604, a65594, trivial, trivial⟩

theorem a65615 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1640.g65615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65616 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1640.g65616 ⟨a65615, trivial⟩

theorem a65617 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1640.g65617 ⟨a65616, a65614, trivial⟩

theorem a65618 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1640.g65618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65619 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1640.g65619 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65620 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65620 ⟨trivial, a65619, trivial⟩

theorem a65621 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65621 ⟨trivial, a65620, trivial⟩

theorem a65622 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65622 ⟨trivial, a65621, trivial⟩

theorem a65623 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1640.g65623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65624 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1640.g65624 ⟨a65623, a65622, a65618, trivial, trivial⟩

theorem a65625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1640.g65625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65626 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1640.g65626 ⟨trivial, trivial, a65625, trivial⟩

theorem a65627 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1640.g65627 ⟨trivial, trivial, a65626, trivial⟩

theorem a65628 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1640.g65628 ⟨trivial, a65627, trivial⟩

theorem a65629 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1640.g65629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65630 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1640.g65630 ⟨a65629, a65628, trivial, trivial, trivial, trivial⟩

theorem a65631 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1640.g65631 ⟨a65630, trivial⟩

theorem a65632 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1640.g65632 ⟨trivial, a65631, trivial, trivial, trivial, a65624, trivial⟩

theorem a65633 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1640.g65633 ⟨a65632, a65617, trivial, trivial, trivial, a65592, trivial⟩

theorem a65634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1640.g65634 ⟨a65633, a65575, a65521, trivial, trivial⟩

theorem a65635 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1640.g65635 ⟨a65634, trivial, trivial⟩

theorem a65636 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1640.g65636 ⟨trivial, trivial, trivial⟩

theorem a65637 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1640.g65637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1640.g65638 ⟨a65637, trivial, a65636, trivial, trivial⟩

theorem a65639 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1640.g65639 ⟨trivial, trivial, trivial, trivial⟩

theorem a65640 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1641.g65640 ⟨trivial, trivial, trivial⟩

theorem a65641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1641.g65641 ⟨trivial, trivial, a65640, trivial⟩

theorem a65642 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1641.g65642 ⟨trivial, trivial, trivial⟩

theorem a65643 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65643 ⟨trivial, a65642, trivial⟩

theorem a65644 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1641.g65644 ⟨trivial, a65643, trivial, trivial, trivial, trivial, a65641, trivial⟩

theorem a65645 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1641.g65645 ⟨a65644, a65639, trivial, trivial⟩

theorem a65646 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65646 ⟨trivial, a65645, trivial⟩

theorem a65647 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1641.g65647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65648 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1641.g65648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65649 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65649 ⟨trivial, a65648, trivial⟩

theorem a65650 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 766 Block1641.g65650 ⟨trivial, a65649, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a65647, trivial⟩

theorem a65651 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1641.g65651 ⟨a65650, a65646, trivial, trivial, trivial, trivial, a65638, trivial⟩

theorem a65652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1641.g65652 ⟨a65651, trivial, trivial⟩

theorem a65653 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1641.g65653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65654 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1641.g65654 ⟨a65653, trivial, trivial⟩

theorem a65655 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1641.g65655 ⟨trivial, trivial, trivial, trivial⟩

theorem a65656 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1641.g65656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a65655, trivial⟩

theorem a65657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1641.g65657 ⟨a65656, a65654, trivial, trivial⟩

theorem a65658 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65658 ⟨trivial, a65657, trivial⟩

theorem a65659 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1641.g65659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65660 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65660 ⟨trivial, a65659, trivial⟩

theorem a65661 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1641.g65661 ⟨trivial, a65660, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65662 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1641.g65662 ⟨a65661, a65658, trivial, trivial⟩

theorem a65663 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1641.g65663 ⟨trivial, trivial, trivial, trivial⟩

theorem a65664 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1641.g65664 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65665 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65665 ⟨trivial, a65664, trivial⟩

theorem a65666 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1641.g65666 ⟨trivial, trivial, a65665, trivial⟩

theorem a65667 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1641.g65667 ⟨trivial, trivial, trivial, trivial⟩

theorem a65668 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1641.g65668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65669 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 94 Block1641.g65669 ⟨a65668, trivial, a65667, trivial, trivial, trivial, trivial, a65666, trivial⟩

theorem a65670 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1641.g65670 ⟨a65669, trivial, a65663, trivial, trivial⟩

theorem a65671 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65671 ⟨trivial, a65670, trivial⟩

theorem a65672 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1641.g65672 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65673 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1641.g65673 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65674 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65674 ⟨trivial, a65673, trivial⟩

theorem a65675 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1641.g65675 ⟨trivial, a65674, trivial, trivial, trivial, trivial, trivial, a65672, trivial⟩

theorem a65676 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1641.g65676 ⟨a65675, a65671, trivial, trivial, trivial⟩

theorem a65677 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65677 ⟨trivial, a65676, trivial⟩

theorem a65678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1641.g65678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65679 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1641.g65679 ⟨trivial, a65678, trivial⟩

theorem a65680 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1642.g65680 ⟨trivial, a65679, trivial, trivial, trivial⟩

theorem a65681 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1642.g65681 ⟨trivial, trivial, trivial, trivial⟩

theorem a65682 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1642.g65682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65683 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block1642.g65683 ⟨a65682, trivial, a65681, trivial, trivial, trivial⟩

theorem a65684 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65684 ⟨trivial, a65683, trivial⟩

theorem a65685 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1642.g65685 ⟨trivial, a65684, trivial, trivial, trivial, trivial⟩

theorem a65686 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65686 ⟨trivial, a65685, trivial⟩

theorem a65687 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1642.g65687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65688 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1642.g65688 ⟨a65687, a65686, trivial, trivial, trivial, trivial, a65680, trivial⟩

theorem a65689 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1642.g65689 ⟨a65688, a65677, trivial, trivial, trivial, a65662, trivial⟩

theorem a65690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1642.g65690 ⟨a65689, trivial, trivial, a65652, trivial⟩

theorem a65691 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1642.g65691 ⟨a65690, a65635, trivial⟩

theorem a65692 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1642.g65692 ⟨trivial, trivial, trivial⟩

theorem a65693 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65693 ⟨trivial, a65692, trivial⟩

theorem a65694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1642.g65694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65695 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1642.g65695 ⟨a65694, trivial⟩

theorem a65696 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1642.g65696 ⟨trivial, trivial, a65695, trivial⟩

theorem a65697 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1642.g65697 ⟨trivial, trivial, trivial, trivial, trivial, a65696, trivial⟩

theorem a65698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1642.g65698 ⟨a65697, a65693, trivial, trivial⟩

theorem a65699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1642.g65699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1642.g65700 ⟨a65699, trivial⟩

theorem a65701 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1642.g65701 ⟨trivial, a65700, trivial, trivial⟩

theorem a65702 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65702 ⟨trivial, a65701, trivial⟩

theorem a65703 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65703 ⟨trivial, a65702, trivial⟩

theorem a65704 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1642.g65704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65705 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1642.g65705 ⟨a65704, trivial, trivial, trivial⟩

theorem a65706 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65706 ⟨trivial, a65705, trivial⟩

theorem a65707 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1642.g65707 ⟨trivial, a65706, trivial, trivial⟩

theorem a65708 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1642.g65708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65709 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1642.g65709 ⟨a65708, trivial, trivial⟩

theorem a65710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1642.g65710 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65711 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65711 ⟨trivial, a65710, trivial⟩

theorem a65712 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1642.g65712 ⟨trivial, trivial, a65711, trivial⟩

theorem a65713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1642.g65713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65714 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65714 ⟨trivial, a65713, trivial⟩

theorem a65715 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65715 ⟨trivial, a65714, trivial⟩

theorem a65716 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1642.g65716 ⟨trivial, a65715, trivial⟩

theorem a65717 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1642.g65717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65718 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1642.g65718 ⟨a65717, a65716, trivial, trivial, trivial, trivial, a65712, trivial⟩

theorem a65719 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1642.g65719 ⟨a65718, a65709, trivial, trivial⟩

theorem a65720 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65720 ⟨trivial, a65719, trivial⟩

theorem a65721 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1643.g65721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65722 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1643.g65722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65723 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65723 ⟨trivial, a65722, trivial⟩

theorem a65724 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1643.g65724 ⟨trivial, a65723, trivial, trivial⟩

theorem a65725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1643.g65725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65726 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65726 ⟨trivial, a65725, trivial⟩

theorem a65727 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65727 ⟨trivial, a65726, trivial⟩

theorem a65728 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65728 ⟨trivial, a65727, trivial⟩

theorem a65729 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1643.g65729 ⟨trivial, a65728, trivial, trivial, trivial⟩

theorem a65730 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65730 ⟨trivial, a65729, trivial⟩

theorem a65731 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1643.g65731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65732 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block1643.g65732 ⟨a65731, a65730, trivial, a65724, trivial, trivial, trivial, trivial, a65721, trivial⟩

theorem a65733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1643.g65733 ⟨a65732, a65720, a65707, a65703, trivial, trivial, a65698, trivial⟩

theorem a65734 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1643.g65734 ⟨a65733, trivial, trivial⟩

theorem a65735 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1643.g65735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1643.g65736 ⟨a65735, trivial, trivial, trivial, trivial⟩

theorem a65737 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1643.g65737 ⟨trivial, trivial, trivial⟩

theorem a65738 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1643.g65738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65739 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1643.g65739 ⟨a65738, a65737, trivial, trivial⟩

theorem a65740 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65740 ⟨trivial, a65739, trivial⟩

theorem a65741 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1643.g65741 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65742 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1643.g65742 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65743 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65743 ⟨trivial, a65742, trivial⟩

theorem a65744 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 766 Block1643.g65744 ⟨trivial, a65743, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a65741, trivial⟩

theorem a65745 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1643.g65745 ⟨a65744, a65740, trivial, trivial, trivial, trivial, a65736, trivial⟩

theorem a65746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1643.g65746 ⟨a65745, trivial, trivial⟩

theorem a65747 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65747 ⟨trivial, a65746, trivial⟩

theorem a65748 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1643.g65748 ⟨trivial, trivial, trivial⟩

theorem a65749 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1643.g65749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1643.g65750 ⟨a65749, a65748, trivial, trivial⟩

theorem a65751 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65751 ⟨trivial, a65750, trivial⟩

theorem a65752 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1643.g65752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1643.g65753 ⟨a65752, a65751, trivial, trivial⟩

theorem a65754 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1643.g65754 ⟨trivial, trivial, trivial⟩

theorem a65755 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1643.g65755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1643.g65756 ⟨a65755, a65754, trivial, trivial⟩

theorem a65757 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65757 ⟨trivial, a65756, trivial⟩

theorem a65758 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1643.g65758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65759 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1643.g65759 ⟨trivial, a65758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
