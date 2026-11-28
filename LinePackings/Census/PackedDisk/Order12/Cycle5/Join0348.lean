module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1392
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1393
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1394
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1395
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0347

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a55680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1392.g55680 ⟨a55679, trivial, a55676, trivial⟩

theorem a55681 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55681 ⟨trivial, trivial, trivial, trivial⟩

theorem a55682 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1392.g55682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55683 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1392.g55683 ⟨a55682, trivial, trivial, trivial⟩

theorem a55684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55684 ⟨trivial, a55683, trivial⟩

theorem a55685 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55685 ⟨trivial, a55684, trivial⟩

theorem a55686 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1392.g55686 ⟨trivial, trivial, trivial⟩

theorem a55687 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1392.g55687 ⟨trivial, trivial, a55686, trivial, trivial, trivial, trivial⟩

theorem a55688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1392.g55688 ⟨a55687, a55685, a55681, trivial⟩

theorem a55689 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55689 ⟨trivial, a55688, trivial⟩

theorem a55690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55690 ⟨trivial, trivial, trivial, trivial⟩

theorem a55691 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1392.g55691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55692 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55692 ⟨trivial, a55691, trivial⟩

theorem a55693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1392.g55693 ⟨trivial, a55692, trivial, trivial, trivial, a55690, trivial⟩

theorem a55694 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1392.g55694 ⟨a55693, a55689, a55680, trivial⟩

theorem a55695 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55695 ⟨trivial, trivial, trivial, trivial⟩

theorem a55696 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1392.g55696 ⟨trivial, trivial, trivial⟩

theorem a55697 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55697 ⟨trivial, trivial, trivial, trivial⟩

theorem a55698 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1392.g55698 ⟨trivial, a55697, trivial, trivial, trivial, trivial⟩

theorem a55699 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1392.g55699 ⟨a55698, a55696, trivial, trivial⟩

theorem a55700 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1392.g55700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55701 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1392.g55701 ⟨a55700, trivial, trivial, trivial⟩

theorem a55702 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55702 ⟨trivial, trivial, trivial, trivial⟩

theorem a55703 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55703 ⟨trivial, trivial, trivial, trivial⟩

theorem a55704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55704 ⟨trivial, a55703, trivial⟩

theorem a55705 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55705 ⟨trivial, a55704, trivial⟩

theorem a55706 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1392.g55706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55707 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1392.g55707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a55706, trivial⟩

theorem a55708 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1392.g55708 ⟨a55707, a55705, a55702, trivial⟩

theorem a55709 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55709 ⟨trivial, a55708, trivial⟩

theorem a55710 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1392.g55710 ⟨trivial, a55709, a55701, trivial⟩

theorem a55711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55711 ⟨trivial, trivial, trivial, trivial⟩

theorem a55712 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1392.g55712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55713 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55713 ⟨trivial, a55712, trivial⟩

theorem a55714 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1392.g55714 ⟨trivial, a55713, trivial, trivial⟩

theorem a55715 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1392.g55715 ⟨trivial, trivial, trivial, trivial⟩

theorem a55716 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1392.g55716 ⟨trivial, a55715, trivial⟩

theorem a55717 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1392.g55717 ⟨trivial, a55716, a55714, trivial, trivial, trivial, a55711, trivial⟩

theorem a55718 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1392.g55718 ⟨a55717, a55710, a55699, trivial⟩

theorem a55719 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1392.g55719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55720 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1393.g55720 ⟨a55719, trivial, trivial, trivial⟩

theorem a55721 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55721 ⟨trivial, a55720, trivial⟩

theorem a55722 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55722 ⟨trivial, a55721, trivial⟩

theorem a55723 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1393.g55723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1393.g55724 ⟨a55723, a55722, trivial, trivial⟩

theorem a55725 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55725 ⟨trivial, a55724, trivial⟩

theorem a55726 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1393.g55726 ⟨trivial, trivial, trivial, trivial⟩

theorem a55727 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55727 ⟨trivial, a55726, trivial⟩

theorem a55728 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1393.g55728 ⟨trivial, a55727, trivial, trivial, trivial⟩

theorem a55729 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1393.g55729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55730 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55730 ⟨trivial, a55729, trivial⟩

theorem a55731 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1393.g55731 ⟨trivial, a55730, trivial, trivial⟩

theorem a55732 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1393.g55732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55733 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55733 ⟨trivial, a55732, trivial⟩

theorem a55734 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1393.g55734 ⟨trivial, a55733, a55731, trivial, trivial, a55728, trivial⟩

theorem a55735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1393.g55735 ⟨a55734, a55725, a55718, trivial⟩

theorem a55736 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1393.g55736 ⟨trivial, trivial, trivial, trivial⟩

theorem a55737 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55737 ⟨trivial, a55736, trivial⟩

theorem a55738 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1393.g55738 ⟨a55737, a55735, trivial⟩

theorem a55739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1393.g55739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55740 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1393.g55740 ⟨trivial, a55739, trivial, trivial⟩

theorem a55741 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1393.g55741 ⟨trivial, trivial, trivial⟩

theorem a55742 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1393.g55742 ⟨trivial, a55741, trivial, a55740, trivial⟩

theorem a55743 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1393.g55743 ⟨trivial, trivial, trivial, trivial⟩

theorem a55744 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55744 ⟨trivial, a55743, trivial⟩

theorem a55745 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1393.g55745 ⟨trivial, a55744, trivial, trivial, trivial⟩

theorem a55746 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1393.g55746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55747 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55747 ⟨trivial, a55746, trivial⟩

theorem a55748 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1393.g55748 ⟨trivial, a55747, trivial, a55745, trivial⟩

theorem a55749 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55749 ⟨trivial, a55748, trivial⟩

theorem a55750 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1393.g55750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55751 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1393.g55751 ⟨a55750, a55749, trivial, trivial, trivial, trivial, a55742, trivial⟩

theorem a55752 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1393.g55752 ⟨a55751, a55738, a55695, a55694, trivial⟩

theorem a55753 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1393.g55753 ⟨a55752, trivial⟩

theorem a55754 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1393.g55754 ⟨trivial, trivial, trivial, trivial⟩

theorem a55755 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1393.g55755 ⟨trivial, trivial, a55754, trivial⟩

theorem a55756 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1393.g55756 ⟨trivial, a55755, trivial⟩

theorem a55757 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1393.g55757 ⟨trivial, a55756, trivial, trivial, trivial⟩

theorem a55758 : GoodAt (mkPar 12 5) tab12 [2, 5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1393.g55758 ⟨a55757, trivial⟩

theorem a55759 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1393.g55759 ⟨a55758, a55753, trivial, trivial⟩

theorem a55760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1394.g55760 ⟨trivial, trivial, trivial, trivial⟩

theorem a55761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1394.g55761 ⟨a55760, trivial⟩

theorem a55762 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1394.g55762 ⟨trivial, trivial, trivial, trivial⟩

theorem a55763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1394.g55763 ⟨a55762, trivial, trivial⟩

theorem a55764 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1394.g55764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55765 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1394.g55765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55766 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1394.g55766 ⟨trivial, a55765, trivial⟩

theorem a55767 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1394.g55767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55768 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1394.g55768 ⟨a55767, a55766, trivial⟩

theorem a55769 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1394.g55769 ⟨trivial, a55768, trivial⟩

theorem a55770 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1394.g55770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55771 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block1394.g55771 ⟨a55770, a55769, trivial, a55764, trivial, trivial⟩

theorem a55772 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1394.g55772 ⟨a55771, a55763, a55761, trivial⟩

theorem a55773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1394.g55773 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1394.g55774 ⟨trivial, trivial, trivial⟩

theorem a55775 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1394.g55775 ⟨trivial, a55774, trivial⟩

theorem a55776 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1394.g55776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55777 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1394.g55777 ⟨a55776, a55775, trivial⟩

theorem a55778 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1394.g55778 ⟨trivial, trivial, a55777, trivial⟩

theorem a55779 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1394.g55779 ⟨trivial, trivial, trivial, trivial⟩

theorem a55780 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1394.g55780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55781 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1394.g55781 ⟨a55780, trivial⟩

theorem a55782 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1394.g55782 ⟨trivial, a55781, trivial⟩

theorem a55783 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1394.g55783 ⟨trivial, a55782, trivial, trivial, trivial, trivial⟩

theorem a55784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1394.g55784 ⟨a55783, trivial, a55779, trivial⟩

theorem a55785 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1394.g55785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55786 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1394.g55786 ⟨a55785, a55784, trivial⟩

theorem a55787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1394.g55787 ⟨trivial, trivial, trivial⟩

theorem a55788 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1394.g55788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55789 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1394.g55789 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55790 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1394.g55790 ⟨trivial, a55789, trivial⟩

theorem a55791 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1394.g55791 ⟨trivial, a55790, trivial⟩

theorem a55792 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1394.g55792 ⟨trivial, a55791, trivial, trivial⟩

theorem a55793 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1394.g55793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55794 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1394.g55794 ⟨a55793, a55792, a55788, trivial, trivial, a55787, trivial⟩

theorem a55795 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1394.g55795 ⟨a55794, a55786, trivial⟩

theorem a55796 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1394.g55796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55797 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1394.g55797 ⟨a55796, trivial, trivial⟩

theorem a55798 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1394.g55798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1394.g55799 ⟨a55798, a55797, trivial⟩

theorem a55800 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1395.g55800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55801 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55801 ⟨trivial, a55800, trivial⟩

theorem a55802 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55802 ⟨trivial, a55801, trivial⟩

theorem a55803 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1395.g55803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1395.g55804 ⟨a55803, a55802, trivial, trivial, trivial⟩

theorem a55805 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1395.g55805 ⟨trivial, trivial, trivial⟩

theorem a55806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1395.g55806 ⟨trivial, a55805, trivial, trivial, trivial, trivial, trivial⟩

theorem a55807 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1395.g55807 ⟨a55806, a55804, trivial⟩

theorem a55808 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1395.g55808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1395.g55809 ⟨trivial, trivial, a55808, trivial⟩

theorem a55810 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1395.g55810 ⟨trivial, trivial, trivial, trivial⟩

theorem a55811 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55811 ⟨trivial, a55810, trivial⟩

theorem a55812 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55812 ⟨trivial, a55811, trivial⟩

theorem a55813 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1395.g55813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55814 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55814 ⟨trivial, a55813, trivial⟩

theorem a55815 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55815 ⟨trivial, a55814, trivial⟩

theorem a55816 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1395.g55816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1395.g55817 ⟨a55816, a55815, a55812, trivial, trivial, a55809, trivial⟩

theorem a55818 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1395.g55818 ⟨a55817, a55807, trivial⟩

theorem a55819 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55819 ⟨trivial, a55818, trivial⟩

theorem a55820 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1395.g55820 ⟨trivial, trivial, trivial, trivial⟩

theorem a55821 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1395.g55821 ⟨a55820, a55819, a55799, trivial⟩

theorem a55822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1395.g55822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55823 ⟨trivial, a55822, trivial⟩

theorem a55824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1395.g55824 ⟨trivial, trivial, trivial⟩

theorem a55825 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55825 ⟨trivial, a55824, trivial⟩

theorem a55826 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1395.g55826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55827 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1395.g55827 ⟨a55826, a55825, a55823, trivial⟩

theorem a55828 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1395.g55828 ⟨trivial, trivial, trivial, trivial⟩

theorem a55829 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1395.g55829 ⟨trivial, trivial, a55828, trivial, trivial⟩

theorem a55830 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1395.g55830 ⟨trivial, trivial, trivial, trivial⟩

theorem a55831 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1395.g55831 ⟨trivial, trivial, trivial⟩

theorem a55832 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1395.g55832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55833 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55833 ⟨trivial, a55832, trivial⟩

theorem a55834 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55834 ⟨trivial, a55833, trivial⟩

theorem a55835 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1395.g55835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55836 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1395.g55836 ⟨a55835, a55834, a55831, trivial⟩

theorem a55837 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1395.g55837 ⟨trivial, a55836, trivial⟩

theorem a55838 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1395.g55838 ⟨trivial, a55837, a55830, trivial⟩

theorem a55839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1395.g55839 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
