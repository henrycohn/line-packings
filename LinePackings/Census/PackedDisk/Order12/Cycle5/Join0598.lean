module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2392
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2393
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2394
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2395
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0597

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a95680 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95680 ⟨trivial, a95679, trivial⟩

theorem a95681 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2392.g95681 ⟨trivial, a95680, trivial, trivial, trivial⟩

theorem a95682 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95682 ⟨trivial, a95681, trivial⟩

theorem a95683 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2392.g95683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95684 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2392.g95684 ⟨a95683, a95682, a95677, trivial, trivial, trivial, trivial, a95670, trivial⟩

theorem a95685 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2392.g95685 ⟨a95684, a95666, a95655, trivial, trivial, trivial, a95640, trivial⟩

theorem a95686 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2392.g95686 ⟨a95685, a95622, trivial, trivial, a95602, trivial⟩

theorem a95687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2392.g95687 ⟨a95686, a95530, trivial⟩

theorem a95688 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2392.g95688 ⟨trivial, trivial, trivial, trivial⟩

theorem a95689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95689 ⟨trivial, a95688, trivial⟩

theorem a95690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2392.g95690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95691 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95691 ⟨trivial, a95690, trivial⟩

theorem a95692 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95692 ⟨trivial, a95691, trivial⟩

theorem a95693 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95693 ⟨trivial, a95692, trivial⟩

theorem a95694 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2392.g95694 ⟨trivial, trivial, trivial, trivial⟩

theorem a95695 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95695 ⟨trivial, a95694, trivial⟩

theorem a95696 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95696 ⟨trivial, a95695, trivial⟩

theorem a95697 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2392.g95697 ⟨trivial, trivial, a95696, trivial, trivial, trivial, trivial, trivial⟩

theorem a95698 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2392.g95698 ⟨a95697, a95693, trivial, trivial, a95689, trivial⟩

theorem a95699 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2392.g95699 ⟨a95698, trivial, trivial⟩

theorem a95700 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2392.g95700 ⟨trivial, trivial, trivial, trivial⟩

theorem a95701 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2392.g95701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95702 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2392.g95702 ⟨a95701, trivial, trivial, trivial, a95700, trivial⟩

theorem a95703 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2392.g95703 ⟨a95702, a95699, trivial⟩

theorem a95704 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95704 ⟨trivial, a95703, trivial⟩

theorem a95705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2392.g95705 ⟨a95704, a95687, trivial⟩

theorem a95706 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2392.g95706 ⟨trivial, trivial, trivial⟩

theorem a95707 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95707 ⟨trivial, a95706, trivial⟩

theorem a95708 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2392.g95708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95709 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2392.g95709 ⟨a95708, a95707, trivial, trivial, trivial⟩

theorem a95710 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95710 ⟨trivial, a95709, trivial⟩

theorem a95711 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2392.g95711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95712 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2392.g95712 ⟨a95711, a95710, trivial, trivial⟩

theorem a95713 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2392.g95713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95714 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2392.g95714 ⟨a95713, a95712, trivial⟩

theorem a95715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2392.g95715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95716 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95716 ⟨trivial, a95715, trivial⟩

theorem a95717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2392.g95717 ⟨trivial, trivial, trivial, trivial⟩

theorem a95718 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2392.g95718 ⟨trivial, a95717, trivial⟩

theorem a95719 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2392.g95719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95720 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2393.g95720 ⟨a95719, a95718, trivial, trivial, trivial⟩

theorem a95721 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2393.g95721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95722 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2393.g95722 ⟨a95721, a95720, trivial⟩

theorem a95723 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95723 ⟨trivial, a95722, trivial⟩

theorem a95724 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2393.g95724 ⟨trivial, a95723, trivial, a95716, trivial⟩

theorem a95725 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2393.g95725 ⟨trivial, trivial, trivial⟩

theorem a95726 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2393.g95726 ⟨trivial, a95725, trivial, trivial, trivial⟩

theorem a95727 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95727 ⟨trivial, a95726, trivial⟩

theorem a95728 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95728 ⟨trivial, a95727, trivial⟩

theorem a95729 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2393.g95729 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95730 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2393.g95730 ⟨a95729, a95728, a95724, trivial⟩

theorem a95731 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2393.g95731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95732 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95732 ⟨trivial, a95731, trivial⟩

theorem a95733 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2393.g95733 ⟨trivial, a95732, trivial, trivial⟩

theorem a95734 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2393.g95734 ⟨trivial, trivial, a95733, trivial⟩

theorem a95735 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2393.g95735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95736 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2393.g95736 ⟨trivial, trivial, trivial, trivial⟩

theorem a95737 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2393.g95737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2393.g95738 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95739 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95739 ⟨trivial, a95738, trivial⟩

theorem a95740 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2393.g95740 ⟨trivial, a95739, a95737, trivial⟩

theorem a95741 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2393.g95741 ⟨a95740, trivial⟩

theorem a95742 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2393.g95742 ⟨trivial, a95741, trivial, a95736, trivial⟩

theorem a95743 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2393.g95743 ⟨trivial, trivial, trivial, trivial⟩

theorem a95744 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95744 ⟨trivial, a95743, trivial⟩

theorem a95745 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2393.g95745 ⟨trivial, a95744, trivial, a95742, trivial⟩

theorem a95746 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2393.g95746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95747 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95747 ⟨trivial, a95746, trivial⟩

theorem a95748 : GoodAt (mkPar 12 5) tab12 [2, 5, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95748 ⟨trivial, a95747, trivial⟩

theorem a95749 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2393.g95749 ⟨trivial, a95748, trivial, trivial, trivial⟩

theorem a95750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2393.g95750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95751 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2393.g95751 ⟨trivial, trivial, trivial, a95750, trivial⟩

theorem a95752 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2393.g95752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2393.g95753 ⟨trivial, trivial, a95752, a95751, trivial⟩

theorem a95754 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95754 ⟨trivial, a95753, trivial⟩

theorem a95755 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2393.g95755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95756 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2393.g95756 ⟨a95755, a95754, trivial, trivial, trivial⟩

theorem a95757 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95757 ⟨trivial, a95756, trivial⟩

theorem a95758 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2393.g95758 ⟨trivial, a95757, trivial⟩

theorem a95759 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2393.g95759 ⟨trivial, trivial, trivial⟩

theorem a95760 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2394.g95760 ⟨a95759, trivial⟩

theorem a95761 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2394.g95761 ⟨a95760, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95762 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2394.g95762 ⟨a95761, a95758, a95749, a95745, a95735, trivial, trivial, a95734, trivial⟩

theorem a95763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2394.g95763 ⟨a95762, a95730, trivial, trivial, a95714, trivial⟩

theorem a95764 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2394.g95764 ⟨a95763, trivial, trivial⟩

theorem a95765 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2394.g95765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2394.g95766 ⟨a95765, trivial, trivial, trivial⟩

theorem a95767 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95767 ⟨trivial, a95766, trivial⟩

theorem a95768 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2394.g95768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2394.g95769 ⟨a95768, a95767, trivial, trivial⟩

theorem a95770 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2394.g95770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2394.g95771 ⟨a95770, a95769, trivial⟩

theorem a95772 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95772 ⟨trivial, a95771, trivial⟩

theorem a95773 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2394.g95773 ⟨trivial, trivial, trivial, trivial⟩

theorem a95774 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2394.g95774 ⟨trivial, trivial, trivial, trivial⟩

theorem a95775 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2394.g95775 ⟨trivial, trivial, a95774, trivial⟩

theorem a95776 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95776 ⟨trivial, a95775, trivial⟩

theorem a95777 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2394.g95777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95778 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 23 Block2394.g95778 ⟨a95777, a95776, trivial, a95773, trivial, trivial, trivial, trivial⟩

theorem a95779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2394.g95779 ⟨a95778, a95772, trivial, trivial⟩

theorem a95780 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2394.g95780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95781 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2394.g95781 ⟨a95780, trivial, trivial⟩

theorem a95782 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95782 ⟨trivial, a95781, trivial⟩

theorem a95783 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2394.g95783 ⟨trivial, a95782, trivial, trivial, trivial⟩

theorem a95784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2394.g95784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95785 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95785 ⟨trivial, a95784, trivial⟩

theorem a95786 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2394.g95786 ⟨trivial, a95785, trivial, trivial, trivial⟩

theorem a95787 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95787 ⟨trivial, a95786, trivial⟩

theorem a95788 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95788 ⟨trivial, a95787, trivial⟩

theorem a95789 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2394.g95789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95790 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2394.g95790 ⟨a95789, a95788, trivial, trivial, trivial, trivial, trivial⟩

theorem a95791 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2394.g95791 ⟨a95790, trivial, trivial⟩

theorem a95792 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95792 ⟨trivial, a95791, trivial⟩

theorem a95793 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2394.g95793 ⟨trivial, trivial, trivial, trivial⟩

theorem a95794 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2394.g95794 ⟨trivial, trivial, a95793, trivial⟩

theorem a95795 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95795 ⟨trivial, a95794, trivial⟩

theorem a95796 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2394.g95796 ⟨trivial, a95795, trivial, trivial, trivial⟩

theorem a95797 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2394.g95797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95798 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2394.g95798 ⟨trivial, a95797, trivial⟩

theorem a95799 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2394.g95799 ⟨trivial, a95798, trivial, trivial, trivial⟩

theorem a95800 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2395.g95800 ⟨trivial, trivial, trivial, a95799, trivial⟩

theorem a95801 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2395.g95801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95802 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2395.g95802 ⟨trivial, trivial, trivial, trivial⟩

theorem a95803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95803 ⟨trivial, a95802, trivial⟩

theorem a95804 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95804 ⟨trivial, a95803, trivial⟩

theorem a95805 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2395.g95805 ⟨trivial, a95804, trivial, trivial⟩

theorem a95806 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95806 ⟨trivial, a95805, trivial⟩

theorem a95807 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2395.g95807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95808 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2395.g95808 ⟨a95807, a95806, trivial, a95801, a95800, trivial, trivial, trivial, a95796, trivial⟩

theorem a95809 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2395.g95809 ⟨a95808, a95792, a95783, trivial, trivial, a95779, trivial⟩

theorem a95810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2395.g95810 ⟨a95809, a95764, trivial⟩

theorem a95811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2395.g95811 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95812 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2395.g95812 ⟨a95811, trivial, trivial⟩

theorem a95813 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2395.g95813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95814 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2395.g95814 ⟨a95813, a95812, trivial⟩

theorem a95815 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2395.g95815 ⟨trivial, trivial, trivial⟩

theorem a95816 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95816 ⟨trivial, a95815, trivial⟩

theorem a95817 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2395.g95817 ⟨trivial, a95816, trivial, trivial⟩

theorem a95818 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95818 ⟨trivial, a95817, trivial⟩

theorem a95819 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95819 ⟨trivial, a95818, trivial⟩

theorem a95820 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2395.g95820 ⟨a95819, trivial⟩

theorem a95821 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2395.g95821 ⟨trivial, trivial, trivial⟩

theorem a95822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95822 ⟨trivial, a95821, trivial⟩

theorem a95823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2395.g95823 ⟨trivial, a95822, trivial, trivial⟩

theorem a95824 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95824 ⟨trivial, a95823, trivial⟩

theorem a95825 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2395.g95825 ⟨trivial, trivial, trivial⟩

theorem a95826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95826 ⟨trivial, a95825, trivial⟩

theorem a95827 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2395.g95827 ⟨trivial, a95826, trivial, trivial⟩

theorem a95828 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95828 ⟨trivial, a95827, trivial⟩

theorem a95829 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95829 ⟨trivial, a95828, trivial⟩

theorem a95830 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2395.g95830 ⟨trivial, a95829, a95824, trivial⟩

theorem a95831 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2395.g95831 ⟨a95830, a95820, a95814, trivial⟩

theorem a95832 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2395.g95832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95833 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2395.g95833 ⟨a95832, trivial, trivial, trivial, trivial⟩

theorem a95834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2395.g95834 ⟨trivial, a95833, trivial⟩

theorem a95835 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2395.g95835 ⟨trivial, trivial, trivial, trivial⟩

theorem a95836 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2395.g95836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95837 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2395.g95837 ⟨a95836, trivial, trivial, trivial, trivial, a95835, trivial⟩

theorem a95838 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2395.g95838 ⟨a95837, a95834, trivial, trivial⟩

theorem a95839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2395.g95839 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
