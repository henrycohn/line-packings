module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0468
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0469
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0470
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0471
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0116

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a18720 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18721 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18722 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18722 ⟨trivial, a18721, trivial⟩

theorem a18723 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0468.g18723 ⟨trivial, a18722, trivial, trivial, trivial, a18720, trivial⟩

theorem a18724 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0468.g18724 ⟨a18723, trivial, a18719, trivial⟩

theorem a18725 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18726 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18726 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18727 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18727 ⟨trivial, a18726, trivial⟩

theorem a18728 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0468.g18728 ⟨trivial, a18727, trivial, trivial, trivial⟩

theorem a18729 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18729 ⟨trivial, a18728, trivial⟩

theorem a18730 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0468.g18730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18731 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0468.g18731 ⟨a18730, a18729, trivial, trivial, trivial, a18725, trivial⟩

theorem a18732 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0468.g18732 ⟨a18731, a18724, trivial⟩

theorem a18733 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18733 ⟨trivial, a18732, trivial⟩

theorem a18734 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18734 ⟨trivial, trivial, trivial, trivial⟩

theorem a18735 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0468.g18735 ⟨trivial, trivial, a18734, trivial⟩

theorem a18736 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18737 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block0468.g18737 ⟨trivial, trivial, trivial, a18736, trivial, trivial⟩

theorem a18738 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18738 ⟨trivial, trivial, trivial, trivial⟩

theorem a18739 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18739 ⟨trivial, trivial, trivial, trivial⟩

theorem a18740 : GoodAt (mkPar 10 4) tab10 [2, 3, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18740 ⟨trivial, a18739, trivial⟩

theorem a18741 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0468.g18741 ⟨trivial, a18740, trivial, a18738, trivial⟩

theorem a18742 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18742 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18743 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18743 ⟨trivial, a18742, trivial⟩

theorem a18744 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0468.g18744 ⟨trivial, a18743, trivial, trivial, trivial⟩

theorem a18745 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0468.g18745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18746 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18746 ⟨trivial, a18745, trivial⟩

theorem a18747 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0468.g18747 ⟨trivial, a18746, a18744, trivial⟩

theorem a18748 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0468.g18748 ⟨trivial, a18747, trivial⟩

theorem a18749 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0468.g18749 ⟨trivial, trivial, trivial, trivial⟩

theorem a18750 : GoodAt (mkPar 10 4) tab10 [5, 6, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0468.g18750 ⟨a18749, trivial⟩

theorem a18751 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block0468.g18751 ⟨a18750, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18752 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 18 Block0468.g18752 ⟨a18751, a18748, trivial, a18741, a18737, trivial, a18735, trivial⟩

theorem a18753 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0468.g18753 ⟨a18752, a18733, a18717, trivial, a18711, trivial⟩

theorem a18754 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0468.g18754 ⟨a18753, a18697, trivial⟩

theorem a18755 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0468.g18755 ⟨trivial, trivial, trivial⟩

theorem a18756 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0468.g18756 ⟨a18755, trivial⟩

theorem a18757 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0468.g18757 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18758 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0468.g18758 ⟨a18757, trivial, trivial, trivial, trivial⟩

theorem a18759 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0468.g18759 ⟨a18758, a18756, trivial⟩

theorem a18760 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18760 ⟨trivial, trivial, trivial, trivial⟩

theorem a18761 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0469.g18761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18762 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0469.g18762 ⟨a18761, trivial, trivial, trivial, a18760, trivial⟩

theorem a18763 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0469.g18763 ⟨a18762, a18759, trivial⟩

theorem a18764 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18764 ⟨trivial, trivial, trivial, trivial⟩

theorem a18765 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0469.g18765 ⟨a18764, trivial, trivial⟩

theorem a18766 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0469.g18766 ⟨trivial, trivial, trivial⟩

theorem a18767 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0469.g18767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18768 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0469.g18768 ⟨a18767, trivial, trivial, trivial⟩

theorem a18769 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0469.g18769 ⟨a18768, a18766, trivial⟩

theorem a18770 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18770 ⟨trivial, trivial, trivial, trivial⟩

theorem a18771 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0469.g18771 ⟨trivial, trivial, trivial⟩

theorem a18772 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0469.g18772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18773 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0469.g18773 ⟨a18772, a18771, trivial, a18770, trivial⟩

theorem a18774 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0469.g18774 ⟨a18773, a18769, trivial⟩

theorem a18775 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18775 ⟨trivial, trivial, trivial, trivial⟩

theorem a18776 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0469.g18776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18777 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0469.g18777 ⟨a18776, trivial, a18775, trivial⟩

theorem a18778 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0469.g18778 ⟨trivial, trivial, trivial⟩

theorem a18779 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0469.g18779 ⟨a18778, trivial⟩

theorem a18780 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0469.g18780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18781 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0469.g18781 ⟨trivial, trivial, trivial, trivial, trivial, a18780, trivial⟩

theorem a18782 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0469.g18782 ⟨a18781, a18779, trivial, trivial, a18777, trivial⟩

theorem a18783 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0469.g18783 ⟨a18782, a18774, trivial⟩

theorem a18784 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18784 ⟨trivial, a18783, trivial⟩

theorem a18785 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0469.g18785 ⟨trivial, trivial, trivial⟩

theorem a18786 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0469.g18786 ⟨trivial, trivial, trivial⟩

theorem a18787 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18787 ⟨trivial, a18786, trivial⟩

theorem a18788 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0469.g18788 ⟨trivial, a18787, trivial, a18785, trivial⟩

theorem a18789 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0469.g18789 ⟨a18788, a18784, a18765, a18763, trivial⟩

theorem a18790 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18790 ⟨trivial, trivial, trivial, trivial⟩

theorem a18791 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0469.g18791 ⟨trivial, a18790, trivial⟩

theorem a18792 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18792 ⟨trivial, trivial, trivial, trivial⟩

theorem a18793 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0469.g18793 ⟨a18792, a18791, trivial, trivial⟩

theorem a18794 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0469.g18794 ⟨trivial, trivial, trivial⟩

theorem a18795 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0469.g18795 ⟨trivial, trivial, trivial, a18794, trivial⟩

theorem a18796 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0469.g18796 ⟨a18795, a18793, trivial⟩

theorem a18797 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0469.g18797 ⟨trivial, trivial, trivial, trivial⟩

theorem a18798 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0469.g18798 ⟨trivial, trivial, a18797, trivial⟩

theorem a18799 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0469.g18799 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18800 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18800 ⟨trivial, a18799, trivial⟩

theorem a18801 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0470.g18801 ⟨trivial, a18800, trivial, trivial⟩

theorem a18802 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0470.g18802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18803 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0470.g18803 ⟨trivial, trivial, trivial, a18802, trivial⟩

theorem a18804 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0470.g18804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18805 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block0470.g18805 ⟨trivial, trivial, a18804, a18803, trivial⟩

theorem a18806 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0470.g18806 ⟨trivial, trivial, trivial, trivial⟩

theorem a18807 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0470.g18807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18808 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0470.g18808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18809 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18809 ⟨trivial, a18808, trivial⟩

theorem a18810 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0470.g18810 ⟨trivial, a18809, trivial, trivial, a18807, trivial⟩

theorem a18811 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18811 ⟨trivial, a18810, trivial⟩

theorem a18812 : GoodAt (mkPar 10 4) tab10 [4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18813 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0470.g18813 ⟨a18812, a18811, a18806, trivial, a18805, trivial⟩

theorem a18814 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0470.g18814 ⟨a18813, a18801, a18798, trivial⟩

theorem a18815 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0470.g18815 ⟨a18814, a18796, trivial⟩

theorem a18816 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18817 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0470.g18817 ⟨trivial, trivial, trivial, a18816, trivial⟩

theorem a18818 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18818 ⟨trivial, a18817, trivial⟩

theorem a18819 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0470.g18819 ⟨trivial, a18818, trivial, trivial, trivial, trivial, trivial⟩

theorem a18820 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0470.g18820 ⟨a18819, trivial, trivial, trivial⟩

theorem a18821 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0470.g18821 ⟨trivial, trivial, trivial, trivial⟩

theorem a18822 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0470.g18822 ⟨trivial, trivial, a18821, trivial⟩

theorem a18823 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0470.g18823 ⟨trivial, trivial, trivial, trivial⟩

theorem a18824 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0470.g18824 ⟨trivial, trivial, trivial, a18823, trivial⟩

theorem a18825 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18825 ⟨trivial, a18824, trivial⟩

theorem a18826 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0470.g18826 ⟨trivial, a18825, trivial, trivial, trivial⟩

theorem a18827 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0470.g18827 ⟨trivial, trivial, trivial, trivial⟩

theorem a18828 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0470.g18828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18829 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18829 ⟨trivial, a18828, trivial⟩

theorem a18830 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0470.g18830 ⟨trivial, a18829, trivial, trivial, trivial⟩

theorem a18831 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18831 ⟨trivial, a18830, trivial⟩

theorem a18832 : GoodAt (mkPar 10 4) tab10 [5, 3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0470.g18832 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18833 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0470.g18833 ⟨a18832, a18831, a18827, trivial, trivial, a18826, trivial⟩

theorem a18834 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0470.g18834 ⟨a18833, a18822, trivial, a18820, trivial⟩

theorem a18835 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0470.g18835 ⟨a18834, a18815, trivial⟩

theorem a18836 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18837 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0470.g18837 ⟨trivial, a18836, trivial⟩

theorem a18838 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0470.g18838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18839 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0470.g18839 ⟨trivial, trivial, trivial, trivial⟩

theorem a18840 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0471.g18840 ⟨trivial, trivial, trivial, a18839, trivial⟩

theorem a18841 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18841 ⟨trivial, a18840, trivial⟩

theorem a18842 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0471.g18842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18843 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0471.g18843 ⟨a18842, a18841, trivial, trivial, trivial, a18838, trivial⟩

theorem a18844 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0471.g18844 ⟨a18843, a18837, trivial, trivial⟩

theorem a18845 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0471.g18845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18846 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0471.g18846 ⟨a18845, trivial, trivial, trivial⟩

theorem a18847 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18847 ⟨trivial, a18846, trivial⟩

theorem a18848 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18849 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18850 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18850 ⟨trivial, a18849, trivial⟩

theorem a18851 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0471.g18851 ⟨trivial, a18850, trivial, trivial, trivial⟩

theorem a18852 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18852 ⟨trivial, a18851, trivial⟩

theorem a18853 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0471.g18853 ⟨trivial, a18852, trivial, trivial, trivial, trivial, a18848, trivial⟩

theorem a18854 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0471.g18854 ⟨a18853, a18847, a18844, trivial⟩

theorem a18855 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18856 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18856 ⟨trivial, a18855, trivial⟩

theorem a18857 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0471.g18857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18858 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0471.g18858 ⟨a18857, trivial, trivial, trivial, trivial⟩

theorem a18859 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0471.g18859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18860 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0471.g18860 ⟨a18859, a18858, trivial⟩

theorem a18861 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18861 ⟨trivial, a18860, trivial⟩

theorem a18862 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0471.g18862 ⟨trivial, a18861, trivial, a18856, trivial⟩

theorem a18863 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18864 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0471.g18864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18865 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18865 ⟨trivial, a18864, trivial⟩

theorem a18866 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0471.g18866 ⟨trivial, a18865, trivial, trivial, trivial, a18863, trivial⟩

theorem a18867 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0471.g18867 ⟨a18866, trivial, trivial, trivial⟩

theorem a18868 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0471.g18868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18869 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0471.g18869 ⟨a18868, a18867, trivial⟩

theorem a18870 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18870 ⟨trivial, a18869, trivial⟩

theorem a18871 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18872 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18872 ⟨trivial, a18871, trivial⟩

theorem a18873 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0471.g18873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18874 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0471.g18874 ⟨a18873, a18872, trivial, trivial, trivial⟩

theorem a18875 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0471.g18875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18876 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18876 ⟨trivial, a18875, trivial⟩

theorem a18877 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0471.g18877 ⟨trivial, a18876, trivial, trivial, trivial⟩

theorem a18878 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0471.g18878 ⟨trivial, a18877, trivial⟩

theorem a18879 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0471.g18879 ⟨trivial, a18878, trivial, a18874, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
