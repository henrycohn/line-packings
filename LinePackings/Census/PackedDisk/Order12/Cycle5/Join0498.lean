module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1992
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1993
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1994
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1995
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0497

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a79680 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1992.g79680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79681 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1992.g79681 ⟨a79680, trivial, trivial, trivial, trivial⟩

theorem a79682 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1992.g79682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79683 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1992.g79683 ⟨a79682, a79681, trivial⟩

theorem a79684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79684 ⟨trivial, a79683, trivial⟩

theorem a79685 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1992.g79685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79686 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79686 ⟨trivial, a79685, trivial⟩

theorem a79687 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1992.g79687 ⟨trivial, trivial, trivial, trivial⟩

theorem a79688 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79688 ⟨trivial, a79687, trivial⟩

theorem a79689 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1992.g79689 ⟨trivial, a79688, trivial, trivial, trivial, trivial, a79686, trivial⟩

theorem a79690 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1992.g79690 ⟨a79689, a79684, trivial, trivial⟩

theorem a79691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1992.g79691 ⟨trivial, trivial, trivial⟩

theorem a79692 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79692 ⟨trivial, a79691, trivial⟩

theorem a79693 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1992.g79693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1992.g79694 ⟨a79693, a79692, trivial, trivial⟩

theorem a79695 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79695 ⟨trivial, a79694, trivial⟩

theorem a79696 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1992.g79696 ⟨trivial, trivial, trivial⟩

theorem a79697 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79697 ⟨trivial, a79696, trivial⟩

theorem a79698 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1992.g79698 ⟨trivial, a79697, trivial, trivial, trivial⟩

theorem a79699 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1992.g79699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79700 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79700 ⟨trivial, a79699, trivial⟩

theorem a79701 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1992.g79701 ⟨trivial, a79700, trivial, trivial, trivial, a79698, trivial⟩

theorem a79702 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1992.g79702 ⟨a79701, a79695, a79690, trivial⟩

theorem a79703 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79703 ⟨trivial, a79702, trivial⟩

theorem a79704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1992.g79704 ⟨trivial, trivial, trivial⟩

theorem a79705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79705 ⟨trivial, a79704, trivial⟩

theorem a79706 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1992.g79706 ⟨trivial, a79705, trivial, trivial⟩

theorem a79707 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1992.g79707 ⟨trivial, trivial, trivial, a79706, trivial⟩

theorem a79708 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1992.g79708 ⟨trivial, trivial, trivial, trivial⟩

theorem a79709 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1992.g79709 ⟨trivial, trivial, a79708, trivial⟩

theorem a79710 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1992.g79710 ⟨trivial, trivial, trivial, trivial⟩

theorem a79711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1992.g79711 ⟨trivial, trivial, trivial⟩

theorem a79712 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79712 ⟨trivial, a79711, trivial⟩

theorem a79713 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1992.g79713 ⟨trivial, a79712, trivial, trivial, trivial⟩

theorem a79714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1992.g79714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79715 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79715 ⟨trivial, a79714, trivial⟩

theorem a79716 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1992.g79716 ⟨trivial, a79715, trivial, a79713, trivial⟩

theorem a79717 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1992.g79717 ⟨trivial, a79716, trivial⟩

theorem a79718 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1992.g79718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79719 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block1992.g79719 ⟨a79718, a79717, a79710, trivial, a79709, trivial, trivial, trivial, a79707, trivial⟩

theorem a79720 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1993.g79720 ⟨a79719, a79703, a79679, a79676, trivial, trivial, a79674, trivial⟩

theorem a79721 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1993.g79721 ⟨a79720, a79664, trivial, trivial⟩

theorem a79722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1993.g79722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79723 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1993.g79723 ⟨a79722, trivial, trivial⟩

theorem a79724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79724 ⟨trivial, a79723, trivial⟩

theorem a79725 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79725 ⟨trivial, a79724, trivial⟩

theorem a79726 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1993.g79726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79727 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1993.g79727 ⟨a79726, a79725, trivial, trivial⟩

theorem a79728 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1993.g79728 ⟨a79727, trivial⟩

theorem a79729 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1993.g79729 ⟨a79728, a79721, trivial⟩

theorem a79730 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1993.g79730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79731 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79731 ⟨trivial, a79730, trivial⟩

theorem a79732 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1993.g79732 ⟨trivial, trivial, trivial, trivial, trivial, a79731, trivial⟩

theorem a79733 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1993.g79733 ⟨a79732, trivial, trivial⟩

theorem a79734 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1993.g79734 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79735 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1993.g79735 ⟨a79734, a79733, trivial⟩

theorem a79736 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79736 ⟨trivial, a79735, trivial⟩

theorem a79737 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1993.g79737 ⟨trivial, trivial, trivial⟩

theorem a79738 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79738 ⟨trivial, a79737, trivial⟩

theorem a79739 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1993.g79739 ⟨trivial, a79738, trivial, trivial⟩

theorem a79740 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1993.g79740 ⟨trivial, trivial, a79739, trivial⟩

theorem a79741 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79741 ⟨trivial, a79740, trivial⟩

theorem a79742 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1993.g79742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79743 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1993.g79743 ⟨a79742, a79741, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79744 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1993.g79744 ⟨a79743, a79736, trivial, trivial⟩

theorem a79745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1993.g79745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1993.g79746 ⟨a79745, trivial, trivial⟩

theorem a79747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79747 ⟨trivial, a79746, trivial⟩

theorem a79748 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1993.g79748 ⟨trivial, trivial, a79747, trivial⟩

theorem a79749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1993.g79749 ⟨trivial, trivial, trivial, trivial⟩

theorem a79750 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1993.g79750 ⟨trivial, trivial, trivial, trivial⟩

theorem a79751 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79751 ⟨trivial, a79750, trivial⟩

theorem a79752 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1993.g79752 ⟨trivial, a79751, a79749, trivial⟩

theorem a79753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1993.g79753 ⟨trivial, trivial, trivial, trivial⟩

theorem a79754 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1993.g79754 ⟨trivial, trivial, trivial, trivial⟩

theorem a79755 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block1993.g79755 ⟨trivial, trivial, a79754, trivial, trivial, trivial, a79753, trivial⟩

theorem a79756 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1993.g79756 ⟨a79755, a79752, trivial, trivial⟩

theorem a79757 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1993.g79757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79758 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1993.g79758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79759 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1993.g79759 ⟨trivial, a79758, trivial⟩

theorem a79760 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1994.g79760 ⟨trivial, a79759, trivial, trivial, trivial, a79757, trivial⟩

theorem a79761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1994.g79761 ⟨a79760, trivial, a79756, trivial⟩

theorem a79762 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79762 ⟨trivial, a79761, trivial⟩

theorem a79763 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1994.g79763 ⟨trivial, trivial, trivial, trivial⟩

theorem a79764 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1994.g79764 ⟨trivial, trivial, trivial, a79763, trivial⟩

theorem a79765 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1994.g79765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79766 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1994.g79766 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79767 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79767 ⟨trivial, a79766, trivial⟩

theorem a79768 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1994.g79768 ⟨trivial, a79767, trivial, a79765, trivial⟩

theorem a79769 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79769 ⟨trivial, a79768, trivial⟩

theorem a79770 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1994.g79770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79771 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1994.g79771 ⟨a79770, a79769, trivial, trivial, trivial, trivial, trivial, a79764, trivial⟩

theorem a79772 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1994.g79772 ⟨a79771, a79762, a79748, trivial, trivial⟩

theorem a79773 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1994.g79773 ⟨a79772, trivial⟩

theorem a79774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1994.g79774 ⟨trivial, trivial, trivial, trivial⟩

theorem a79775 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1994.g79775 ⟨trivial, a79774, trivial, trivial⟩

theorem a79776 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1994.g79776 ⟨trivial, trivial, a79775, trivial⟩

theorem a79777 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79777 ⟨trivial, a79776, trivial⟩

theorem a79778 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1994.g79778 ⟨trivial, a79777, trivial, trivial, trivial⟩

theorem a79779 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1994.g79779 ⟨a79778, trivial⟩

theorem a79780 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1994.g79780 ⟨a79779, a79773, trivial, trivial, a79744, trivial⟩

theorem a79781 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1994.g79781 ⟨a79780, a79729, a79607, trivial, a79600, trivial⟩

theorem a79782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1994.g79782 ⟨a79781, a79561, trivial, trivial⟩

theorem a79783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1994.g79783 ⟨a79782, trivial, trivial⟩

theorem a79784 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1994.g79784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79785 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1994.g79785 ⟨a79784, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79786 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1994.g79786 ⟨a79785, trivial, trivial, trivial⟩

theorem a79787 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1994.g79787 ⟨trivial, trivial, trivial⟩

theorem a79788 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1994.g79788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79789 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1994.g79789 ⟨a79788, trivial, trivial⟩

theorem a79790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1994.g79790 ⟨trivial, trivial, a79789, trivial⟩

theorem a79791 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1994.g79791 ⟨trivial, trivial, trivial, trivial⟩

theorem a79792 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79792 ⟨trivial, a79791, trivial⟩

theorem a79793 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1994.g79793 ⟨trivial, trivial, trivial, trivial⟩

theorem a79794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79794 ⟨trivial, a79793, trivial⟩

theorem a79795 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79795 ⟨trivial, a79794, trivial⟩

theorem a79796 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1994.g79796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79797 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1994.g79797 ⟨a79796, a79795, trivial, trivial⟩

theorem a79798 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79798 ⟨trivial, a79797, trivial⟩

theorem a79799 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1994.g79799 ⟨trivial, a79798, trivial⟩

theorem a79800 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1995.g79800 ⟨trivial, trivial, trivial, trivial⟩

theorem a79801 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1995.g79801 ⟨trivial, trivial, trivial, a79800, trivial⟩

theorem a79802 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1995.g79802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79803 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1995.g79803 ⟨trivial, trivial, a79802, trivial⟩

theorem a79804 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79804 ⟨trivial, a79803, trivial⟩

theorem a79805 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1995.g79805 ⟨trivial, a79804, trivial, trivial, trivial, trivial, trivial, trivial, a79801, trivial⟩

theorem a79806 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1995.g79806 ⟨a79805, a79799, a79792, trivial, trivial, a79790, trivial⟩

theorem a79807 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1995.g79807 ⟨a79806, trivial, trivial⟩

theorem a79808 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79808 ⟨trivial, a79807, trivial⟩

theorem a79809 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1995.g79809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79810 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1995.g79810 ⟨a79809, trivial, trivial, trivial, trivial⟩

theorem a79811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1995.g79811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79812 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1995.g79812 ⟨a79811, trivial, trivial⟩

theorem a79813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79813 ⟨trivial, a79812, trivial⟩

theorem a79814 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79814 ⟨trivial, a79813, trivial⟩

theorem a79815 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1995.g79815 ⟨trivial, trivial, trivial, trivial⟩

theorem a79816 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79816 ⟨trivial, a79815, trivial⟩

theorem a79817 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1995.g79817 ⟨trivial, a79816, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79818 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1995.g79818 ⟨a79817, a79814, trivial, trivial⟩

theorem a79819 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79819 ⟨trivial, a79818, trivial⟩

theorem a79820 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1995.g79820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79821 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79821 ⟨trivial, a79820, trivial⟩

theorem a79822 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1995.g79822 ⟨trivial, a79821, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79823 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1995.g79823 ⟨a79822, a79819, trivial, trivial, trivial, trivial, trivial, trivial, a79810, trivial⟩

theorem a79824 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1995.g79824 ⟨a79823, a79808, a79787, trivial, trivial, a79786, trivial⟩

theorem a79825 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1995.g79825 ⟨a79824, trivial, trivial⟩

theorem a79826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1995.g79826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79827 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1995.g79827 ⟨a79826, trivial, trivial⟩

theorem a79828 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1995.g79828 ⟨trivial, trivial, a79827, trivial⟩

theorem a79829 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1995.g79829 ⟨trivial, trivial, trivial, trivial⟩

theorem a79830 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79830 ⟨trivial, a79829, trivial⟩

theorem a79831 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1995.g79831 ⟨trivial, trivial, trivial⟩

theorem a79832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1995.g79832 ⟨trivial, trivial, trivial⟩

theorem a79833 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1995.g79833 ⟨trivial, a79832, trivial⟩

theorem a79834 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1995.g79834 ⟨trivial, a79833, trivial, trivial⟩

theorem a79835 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1995.g79835 ⟨trivial, trivial, trivial, a79834, trivial⟩

theorem a79836 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1995.g79836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79837 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block1995.g79837 ⟨a79836, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a79835, trivial⟩

theorem a79838 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1995.g79838 ⟨a79837, a79831, a79830, trivial, trivial, a79828, trivial⟩

theorem a79839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1995.g79839 ⟨a79838, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
