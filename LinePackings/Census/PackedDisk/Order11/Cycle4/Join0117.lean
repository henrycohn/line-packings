module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0468
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0469
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0470
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0471
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0116

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a18720 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18720 ⟨trivial, trivial, trivial, trivial⟩

theorem a18721 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0468.g18721 ⟨trivial, trivial, a18720, trivial⟩

theorem a18722 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18722 ⟨trivial, a18721, trivial⟩

theorem a18723 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0468.g18723 ⟨trivial, a18722, trivial, trivial, a18719, trivial⟩

theorem a18724 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18724 ⟨trivial, a18723, trivial⟩

theorem a18725 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0468.g18725 ⟨trivial, a18724, trivial, trivial, trivial, trivial, trivial, a18718, trivial⟩

theorem a18726 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0468.g18726 ⟨a18725, a18716, a18681, a18678, a18677, trivial⟩

theorem a18727 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18727 ⟨trivial, trivial, trivial, trivial⟩

theorem a18728 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18729 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18729 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18730 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0468.g18730 ⟨trivial, trivial, trivial, a18729, trivial⟩

theorem a18731 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18731 ⟨trivial, a18730, trivial⟩

theorem a18732 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0468.g18732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18733 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block0468.g18733 ⟨a18732, a18731, trivial, a18728, trivial, trivial⟩

theorem a18734 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0468.g18734 ⟨a18733, trivial, a18727, trivial⟩

theorem a18735 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18735 ⟨trivial, trivial, trivial, trivial⟩

theorem a18736 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18736 ⟨trivial, trivial, trivial, trivial⟩

theorem a18737 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0468.g18737 ⟨a18736, trivial, trivial⟩

theorem a18738 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18739 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18740 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0468.g18740 ⟨trivial, trivial, a18739, trivial⟩

theorem a18741 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18742 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18742 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18743 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0468.g18743 ⟨trivial, trivial, trivial, a18742, trivial⟩

theorem a18744 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18744 ⟨trivial, a18743, trivial⟩

theorem a18745 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0468.g18745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18746 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0468.g18746 ⟨a18745, a18744, trivial, trivial, a18741, trivial⟩

theorem a18747 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18747 ⟨trivial, a18746, trivial⟩

theorem a18748 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0468.g18748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18749 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0468.g18749 ⟨a18748, a18747, a18740, a18738, trivial, trivial, trivial⟩

theorem a18750 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0468.g18750 ⟨a18749, a18737, a18735, a18734, trivial⟩

theorem a18751 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18751 ⟨trivial, trivial, trivial, trivial⟩

theorem a18752 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0468.g18752 ⟨trivial, trivial, a18751, trivial⟩

theorem a18753 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18753 ⟨trivial, trivial, trivial, trivial⟩

theorem a18754 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18754 ⟨trivial, a18753, trivial⟩

theorem a18755 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0468.g18755 ⟨trivial, a18754, a18752, trivial, trivial⟩

theorem a18756 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18757 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0468.g18757 ⟨a18756, trivial, trivial, trivial⟩

theorem a18758 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18758 ⟨trivial, trivial, trivial, trivial⟩

theorem a18759 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0468.g18759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18760 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0469.g18760 ⟨a18759, a18758, a18757, trivial⟩

theorem a18761 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18761 ⟨trivial, trivial, trivial, trivial⟩

theorem a18762 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0469.g18762 ⟨a18761, trivial, a18760, trivial⟩

theorem a18763 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18763 ⟨trivial, trivial, trivial, trivial⟩

theorem a18764 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0469.g18764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18765 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0469.g18765 ⟨a18764, trivial, a18763, trivial⟩

theorem a18766 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18766 ⟨trivial, trivial, trivial, trivial⟩

theorem a18767 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0469.g18767 ⟨trivial, trivial, a18766, trivial⟩

theorem a18768 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0469.g18768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18769 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0469.g18769 ⟨a18768, trivial, trivial, trivial, trivial⟩

theorem a18770 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0469.g18770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18771 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0469.g18771 ⟨a18770, trivial, a18769, trivial⟩

theorem a18772 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18772 ⟨trivial, a18771, trivial⟩

theorem a18773 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18773 ⟨trivial, a18772, trivial⟩

theorem a18774 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0469.g18774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18775 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0469.g18775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18776 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18776 ⟨trivial, a18775, trivial⟩

theorem a18777 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0469.g18777 ⟨trivial, a18776, trivial, trivial⟩

theorem a18778 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0469.g18778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18779 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18779 ⟨trivial, a18778, trivial⟩

theorem a18780 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0469.g18780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18781 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0469.g18781 ⟨a18780, a18779, a18777, a18774, trivial, trivial, trivial⟩

theorem a18782 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0469.g18782 ⟨a18781, a18773, a18767, a18765, trivial⟩

theorem a18783 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18783 ⟨trivial, trivial, trivial, trivial⟩

theorem a18784 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0469.g18784 ⟨trivial, trivial, a18783, trivial, trivial⟩

theorem a18785 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0469.g18785 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18786 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0469.g18786 ⟨a18785, trivial, trivial, trivial⟩

theorem a18787 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0469.g18787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18788 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0469.g18788 ⟨a18787, trivial, a18786, trivial⟩

theorem a18789 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18789 ⟨trivial, trivial, trivial, trivial⟩

theorem a18790 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18790 ⟨trivial, a18789, trivial⟩

theorem a18791 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18791 ⟨trivial, a18790, trivial⟩

theorem a18792 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0469.g18792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18793 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0469.g18793 ⟨a18792, a18791, trivial, trivial, trivial⟩

theorem a18794 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18794 ⟨trivial, trivial, trivial, trivial⟩

theorem a18795 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18795 ⟨trivial, a18794, trivial⟩

theorem a18796 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18796 ⟨trivial, a18795, trivial⟩

theorem a18797 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18797 ⟨trivial, trivial, trivial, trivial⟩

theorem a18798 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0469.g18798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18799 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0469.g18799 ⟨a18798, trivial, a18797, trivial⟩

theorem a18800 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18800 ⟨trivial, a18799, trivial⟩

theorem a18801 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18802 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0470.g18802 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18803 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18803 ⟨trivial, a18802, trivial⟩

theorem a18804 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0470.g18804 ⟨trivial, a18803, trivial, trivial, trivial, a18801, trivial⟩

theorem a18805 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0470.g18805 ⟨a18804, a18800, a18796, a18793, trivial⟩

theorem a18806 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18806 ⟨trivial, a18805, trivial⟩

theorem a18807 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0470.g18807 ⟨trivial, trivial, trivial, trivial⟩

theorem a18808 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0470.g18808 ⟨a18807, a18806, a18788, trivial⟩

theorem a18809 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18810 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0470.g18810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18811 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0470.g18811 ⟨a18810, trivial, trivial, a18809, trivial⟩

theorem a18812 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18813 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18814 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18815 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18815 ⟨trivial, a18814, trivial⟩

theorem a18816 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0470.g18816 ⟨trivial, a18815, trivial, trivial, trivial, trivial⟩

theorem a18817 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18817 ⟨trivial, a18816, trivial⟩

theorem a18818 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0470.g18818 ⟨trivial, a18817, a18813, trivial⟩

theorem a18819 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18820 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18821 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18821 ⟨trivial, a18820, trivial⟩

theorem a18822 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0470.g18822 ⟨trivial, a18821, trivial, trivial, a18819, trivial⟩

theorem a18823 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18823 ⟨trivial, a18822, trivial⟩

theorem a18824 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0470.g18824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18825 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0470.g18825 ⟨a18824, a18823, a18818, a18812, trivial, trivial, a18811, trivial⟩

theorem a18826 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0470.g18826 ⟨a18825, a18808, a18784, a18782, trivial⟩

theorem a18827 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18827 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18828 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0470.g18828 ⟨trivial, trivial, trivial, a18827, trivial⟩

theorem a18829 : GoodAt (mkPar 11 4) tab11 [1, 4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18829 ⟨trivial, a18828, trivial⟩

theorem a18830 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0470.g18830 ⟨a18829, a18826, trivial⟩

theorem a18831 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18832 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18833 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0470.g18833 ⟨trivial, trivial, a18832, trivial, trivial⟩

theorem a18834 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0470.g18834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18835 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0470.g18835 ⟨a18834, a18833, trivial, a18831, trivial⟩

theorem a18836 : GoodAt (mkPar 11 4) tab11 [4, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18837 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18838 : GoodAt (mkPar 11 4) tab11 [5, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0470.g18838 ⟨trivial, trivial, a18837, trivial⟩

theorem a18839 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18840 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18841 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18842 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0471.g18842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18843 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0471.g18843 ⟨a18842, trivial, trivial, a18841, trivial⟩

theorem a18844 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18844 ⟨trivial, a18843, trivial⟩

theorem a18845 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0471.g18845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18846 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0471.g18846 ⟨a18845, a18844, a18840, trivial, a18839, trivial⟩

theorem a18847 : GoodAt (mkPar 11 4) tab11 [6, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18847 ⟨trivial, a18846, trivial⟩

theorem a18848 : GoodAt (mkPar 11 4) tab11 [0, 8, 7, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0471.g18848 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18849 : GoodAt (mkPar 11 4) tab11 [8, 7, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0471.g18849 ⟨a18848, trivial⟩

theorem a18850 : GoodAt (mkPar 11 4) tab11 [7, 5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 9 255 Block0471.g18850 ⟨a18849, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18851 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0471.g18851 ⟨a18850, a18847, a18838, a18836, trivial, trivial, trivial, a18835, trivial⟩

theorem a18852 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0471.g18852 ⟨a18851, a18830, a18762, a18755, trivial, a18750, trivial⟩

theorem a18853 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 1, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18854 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 1, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0471.g18854 ⟨trivial, trivial, trivial, trivial⟩

theorem a18855 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0471.g18855 ⟨trivial, a18854, trivial, a18853, trivial⟩

theorem a18856 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18856 ⟨trivial, a18855, trivial⟩

theorem a18857 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0471.g18857 ⟨trivial, a18856, trivial, trivial, trivial, trivial, trivial⟩

theorem a18858 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0471.g18858 ⟨a18857, trivial⟩

theorem a18859 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0471.g18859 ⟨a18858, a18852, trivial⟩

theorem a18860 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0471.g18860 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18861 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18862 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0471.g18862 ⟨trivial, trivial, a18861, trivial⟩

theorem a18863 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0471.g18863 ⟨trivial, trivial, trivial, trivial⟩

theorem a18864 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0471.g18864 ⟨trivial, trivial, trivial, trivial⟩

theorem a18865 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18865 ⟨trivial, a18864, trivial⟩

theorem a18866 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18866 ⟨trivial, a18865, trivial⟩

theorem a18867 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0471.g18867 ⟨trivial, a18866, trivial, a18863, trivial⟩

theorem a18868 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18869 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0471.g18869 ⟨trivial, trivial, trivial, a18868, trivial⟩

theorem a18870 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18870 ⟨trivial, a18869, trivial⟩

theorem a18871 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0471.g18871 ⟨trivial, a18870, trivial, trivial⟩

theorem a18872 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0471.g18872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18873 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0471.g18873 ⟨a18872, a18871, trivial, trivial, a18867, trivial⟩

theorem a18874 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18874 ⟨trivial, a18873, trivial⟩

theorem a18875 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0471.g18875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18876 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0471.g18876 ⟨a18875, a18874, a18862, trivial, trivial, a18860, trivial⟩

theorem a18877 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18878 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0471.g18878 ⟨trivial, trivial, trivial, trivial⟩

theorem a18879 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 6, 6, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0471.g18879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
