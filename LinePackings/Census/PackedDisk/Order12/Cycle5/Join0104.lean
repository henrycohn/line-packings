module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0416
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0417
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0418
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0419
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0103

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a16640 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0416.g16640 ⟨a16639, a16638, a16634, trivial, trivial⟩

theorem a16641 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16641 ⟨trivial, a16640, trivial⟩

theorem a16642 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0416.g16642 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16643 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0416.g16643 ⟨trivial, trivial, trivial, trivial⟩

theorem a16644 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0416.g16644 ⟨trivial, trivial, a16643, trivial, trivial, trivial, trivial, a16642, trivial⟩

theorem a16645 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0416.g16645 ⟨a16644, a16641, a16633, trivial, trivial, a16626, trivial⟩

theorem a16646 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0416.g16646 ⟨a16645, a16614, a16586, trivial⟩

theorem a16647 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0416.g16647 ⟨trivial, trivial, trivial, trivial⟩

theorem a16648 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0416.g16648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0416.g16649 ⟨a16648, a16647, trivial, trivial⟩

theorem a16650 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0416.g16650 ⟨trivial, trivial, a16649, trivial⟩

theorem a16651 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16651 ⟨trivial, a16650, trivial⟩

theorem a16652 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0416.g16652 ⟨a16651, a16646, trivial⟩

theorem a16653 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0416.g16653 ⟨trivial, trivial, trivial⟩

theorem a16654 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16654 ⟨trivial, a16653, trivial⟩

theorem a16655 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0416.g16655 ⟨trivial, a16654, trivial, trivial, trivial⟩

theorem a16656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0416.g16656 ⟨trivial, trivial, a16655, trivial, trivial⟩

theorem a16657 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0416.g16657 ⟨trivial, trivial, trivial, trivial⟩

theorem a16658 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16658 ⟨trivial, a16657, trivial⟩

theorem a16659 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16659 ⟨trivial, a16658, trivial⟩

theorem a16660 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0416.g16660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16661 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0416.g16661 ⟨trivial, trivial, trivial, trivial⟩

theorem a16662 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16662 ⟨trivial, a16661, trivial⟩

theorem a16663 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16663 ⟨trivial, a16662, trivial⟩

theorem a16664 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16664 ⟨trivial, a16663, trivial⟩

theorem a16665 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0416.g16665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0416.g16666 ⟨a16665, a16664, trivial, a16660, trivial, trivial, trivial, a16659, trivial⟩

theorem a16667 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0416.g16667 ⟨a16666, a16656, trivial, trivial⟩

theorem a16668 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0416.g16668 ⟨trivial, trivial, trivial, trivial⟩

theorem a16669 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0416.g16669 ⟨trivial, trivial, trivial⟩

theorem a16670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16670 ⟨trivial, a16669, trivial⟩

theorem a16671 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16671 ⟨trivial, a16670, trivial⟩

theorem a16672 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0416.g16672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16673 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0416.g16673 ⟨a16672, a16671, trivial, trivial⟩

theorem a16674 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16674 ⟨trivial, a16673, trivial⟩

theorem a16675 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0416.g16675 ⟨trivial, a16674, trivial, a16668, trivial⟩

theorem a16676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0416.g16676 ⟨trivial, trivial, trivial⟩

theorem a16677 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0416.g16677 ⟨trivial, a16676, trivial⟩

theorem a16678 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0416.g16678 ⟨trivial, a16677, trivial, trivial, trivial⟩

theorem a16679 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0416.g16679 ⟨trivial, trivial, a16678, trivial⟩

theorem a16680 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0417.g16680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16681 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 239 Block0417.g16681 ⟨trivial, trivial, trivial, a16680, trivial, trivial, trivial, trivial, trivial⟩

theorem a16682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0417.g16682 ⟨a16681, a16679, trivial, trivial⟩

theorem a16683 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16683 ⟨trivial, a16682, trivial⟩

theorem a16684 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0417.g16684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16685 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0417.g16685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16686 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16686 ⟨trivial, a16685, trivial⟩

theorem a16687 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0417.g16687 ⟨trivial, a16686, trivial, trivial, trivial, trivial, trivial, a16684, trivial⟩

theorem a16688 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0417.g16688 ⟨a16687, a16683, a16675, a16667, trivial⟩

theorem a16689 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16689 ⟨trivial, trivial, trivial⟩

theorem a16690 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16690 ⟨trivial, trivial, trivial⟩

theorem a16691 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0417.g16691 ⟨trivial, trivial, a16690, trivial⟩

theorem a16692 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16692 ⟨trivial, trivial, trivial⟩

theorem a16693 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16693 ⟨trivial, a16692, trivial⟩

theorem a16694 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0417.g16694 ⟨trivial, a16693, a16691, a16689, trivial⟩

theorem a16695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16695 ⟨trivial, trivial, trivial⟩

theorem a16696 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16696 ⟨trivial, a16695, trivial⟩

theorem a16697 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0417.g16697 ⟨trivial, a16696, trivial, trivial⟩

theorem a16698 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0417.g16698 ⟨trivial, trivial, a16697, trivial⟩

theorem a16699 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0417.g16699 ⟨trivial, trivial, a16698, trivial⟩

theorem a16700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0417.g16700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16701 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0417.g16701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16702 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0417.g16702 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0417.g16703 ⟨a16702, trivial, a16701, trivial⟩

theorem a16704 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0417.g16704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16705 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0417.g16705 ⟨a16704, a16703, trivial⟩

theorem a16706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0417.g16706 ⟨trivial, trivial, trivial, trivial⟩

theorem a16707 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0417.g16707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16708 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0417.g16708 ⟨a16707, trivial, trivial, trivial, trivial, a16706, trivial⟩

theorem a16709 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0417.g16709 ⟨a16708, a16705, trivial⟩

theorem a16710 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16710 ⟨trivial, a16709, trivial⟩

theorem a16711 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16711 ⟨trivial, trivial, trivial⟩

theorem a16712 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16712 ⟨trivial, a16711, trivial⟩

theorem a16713 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16713 ⟨trivial, trivial, trivial⟩

theorem a16714 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0417.g16714 ⟨trivial, trivial, a16713, trivial⟩

theorem a16715 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0417.g16715 ⟨trivial, a16714, trivial⟩

theorem a16716 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0417.g16716 ⟨trivial, a16715, trivial, trivial, trivial, trivial, trivial, a16712, trivial⟩

theorem a16717 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0417.g16717 ⟨a16716, a16710, a16700, trivial, trivial⟩

theorem a16718 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0417.g16718 ⟨trivial, trivial, trivial, trivial⟩

theorem a16719 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0417.g16719 ⟨trivial, trivial, trivial⟩

theorem a16720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0418.g16720 ⟨trivial, trivial, trivial⟩

theorem a16721 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16721 ⟨trivial, a16720, trivial⟩

theorem a16722 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0418.g16722 ⟨trivial, a16721, a16719, trivial⟩

theorem a16723 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0418.g16723 ⟨trivial, trivial, a16722, trivial⟩

theorem a16724 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0418.g16724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0418.g16725 ⟨a16724, trivial, trivial, trivial⟩

theorem a16726 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0418.g16726 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16727 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0418.g16727 ⟨a16726, a16725, trivial⟩

theorem a16728 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0418.g16728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16729 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0418.g16729 ⟨a16728, a16727, trivial⟩

theorem a16730 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16730 ⟨trivial, a16729, trivial⟩

theorem a16731 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0418.g16731 ⟨trivial, trivial, trivial, trivial⟩

theorem a16732 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0418.g16732 ⟨trivial, trivial, trivial, trivial⟩

theorem a16733 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16733 ⟨trivial, a16732, trivial⟩

theorem a16734 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 175 Block0418.g16734 ⟨trivial, a16733, trivial, a16731, trivial, trivial, trivial, trivial, trivial⟩

theorem a16735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0418.g16735 ⟨a16734, a16730, a16723, trivial, trivial⟩

theorem a16736 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16736 ⟨trivial, a16735, trivial⟩

theorem a16737 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0418.g16737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16738 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0418.g16738 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16739 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16739 ⟨trivial, a16738, trivial⟩

theorem a16740 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0418.g16740 ⟨trivial, a16739, trivial, trivial, trivial, trivial, a16737, trivial⟩

theorem a16741 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0418.g16741 ⟨a16740, a16736, a16718, a16717, trivial⟩

theorem a16742 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0418.g16742 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16743 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16743 ⟨trivial, a16742, trivial⟩

theorem a16744 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0418.g16744 ⟨a16743, a16741, trivial⟩

theorem a16745 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0418.g16745 ⟨trivial, trivial, trivial⟩

theorem a16746 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16746 ⟨trivial, a16745, trivial⟩

theorem a16747 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16747 ⟨trivial, a16746, trivial⟩

theorem a16748 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0418.g16748 ⟨trivial, a16747, trivial, trivial, trivial⟩

theorem a16749 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0418.g16749 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16750 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16750 ⟨trivial, a16749, trivial⟩

theorem a16751 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0418.g16751 ⟨trivial, a16750, trivial, trivial, a16748, trivial⟩

theorem a16752 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0418.g16752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16753 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0418.g16753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16754 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0418.g16754 ⟨trivial, trivial, a16753, trivial⟩

theorem a16755 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0418.g16755 ⟨trivial, trivial, trivial⟩

theorem a16756 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16756 ⟨trivial, a16755, trivial⟩

theorem a16757 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0418.g16757 ⟨trivial, a16756, trivial⟩

theorem a16758 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0418.g16758 ⟨trivial, a16757, trivial, trivial, trivial, trivial⟩

theorem a16759 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0418.g16759 ⟨trivial, trivial, trivial⟩

theorem a16760 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0419.g16760 ⟨trivial, a16759, trivial, trivial, trivial, trivial⟩

theorem a16761 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16761 ⟨trivial, a16760, trivial⟩

theorem a16762 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0419.g16762 ⟨trivial, a16761, trivial, trivial, a16758, trivial⟩

theorem a16763 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16763 ⟨trivial, a16762, trivial⟩

theorem a16764 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0419.g16764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16765 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0419.g16765 ⟨a16764, a16763, a16754, a16752, trivial, trivial, trivial, trivial, a16751, trivial⟩

theorem a16766 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0419.g16766 ⟨a16765, a16744, a16699, a16694, trivial, trivial, a16688, trivial⟩

theorem a16767 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0419.g16767 ⟨a16766, a16652, a16513, a16502, trivial⟩

theorem a16768 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0419.g16768 ⟨trivial, trivial, trivial, trivial⟩

theorem a16769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0419.g16769 ⟨trivial, trivial, trivial⟩

theorem a16770 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16770 ⟨trivial, a16769, trivial⟩

theorem a16771 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16771 ⟨trivial, a16770, trivial⟩

theorem a16772 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0419.g16772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0419.g16773 ⟨a16772, a16771, trivial, trivial⟩

theorem a16774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16774 ⟨trivial, a16773, trivial⟩

theorem a16775 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0419.g16775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0419.g16776 ⟨a16775, a16774, a16768, trivial⟩

theorem a16777 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0419.g16777 ⟨trivial, trivial, trivial, trivial⟩

theorem a16778 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0419.g16778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16779 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0419.g16779 ⟨a16778, a16777, trivial, trivial⟩

theorem a16780 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0419.g16780 ⟨trivial, trivial, a16779, trivial⟩

theorem a16781 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16781 ⟨trivial, a16780, trivial⟩

theorem a16782 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0419.g16782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16783 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0419.g16783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16784 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16784 ⟨trivial, a16783, trivial⟩

theorem a16785 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0419.g16785 ⟨trivial, a16784, trivial, trivial, trivial, trivial, a16782, trivial⟩

theorem a16786 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0419.g16786 ⟨a16785, a16781, trivial, a16776, trivial⟩

theorem a16787 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16787 ⟨trivial, a16786, trivial⟩

theorem a16788 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0419.g16788 ⟨a16787, a16767, trivial⟩

theorem a16789 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0419.g16789 ⟨trivial, trivial, trivial⟩

theorem a16790 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16790 ⟨trivial, a16789, trivial⟩

theorem a16791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0419.g16791 ⟨trivial, a16790, trivial, trivial, trivial, trivial⟩

theorem a16792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0419.g16792 ⟨a16791, trivial, trivial, trivial⟩

theorem a16793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0419.g16793 ⟨trivial, trivial, trivial⟩

theorem a16794 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0419.g16794 ⟨trivial, a16793, trivial⟩

theorem a16795 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0419.g16795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16796 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0419.g16796 ⟨a16795, a16794, trivial, trivial⟩

theorem a16797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0419.g16797 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16798 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0419.g16798 ⟨a16797, a16796, trivial⟩

theorem a16799 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0419.g16799 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
