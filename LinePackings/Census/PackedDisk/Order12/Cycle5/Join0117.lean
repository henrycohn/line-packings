module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0468
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0469
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0470
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0471
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0116

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a18720 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0468.g18720 ⟨trivial, trivial, trivial, trivial⟩

theorem a18721 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18721 ⟨trivial, a18720, trivial⟩

theorem a18722 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18722 ⟨trivial, a18721, trivial⟩

theorem a18723 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0468.g18723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18724 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0468.g18724 ⟨a18723, a18722, trivial, trivial, trivial⟩

theorem a18725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0468.g18725 ⟨a18724, trivial, trivial⟩

theorem a18726 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18726 ⟨trivial, a18725, trivial⟩

theorem a18727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0468.g18727 ⟨trivial, trivial, trivial, trivial⟩

theorem a18728 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0468.g18728 ⟨trivial, trivial, trivial, trivial⟩

theorem a18729 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18729 ⟨trivial, a18728, trivial⟩

theorem a18730 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18730 ⟨trivial, a18729, trivial⟩

theorem a18731 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0468.g18731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18732 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0468.g18732 ⟨a18731, a18730, trivial, trivial, a18727, trivial⟩

theorem a18733 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0468.g18733 ⟨a18732, a18726, trivial⟩

theorem a18734 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18734 ⟨trivial, a18733, trivial⟩

theorem a18735 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0468.g18735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18736 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0468.g18736 ⟨trivial, trivial, trivial⟩

theorem a18737 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0468.g18737 ⟨trivial, trivial, a18736, trivial⟩

theorem a18738 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18738 ⟨trivial, a18737, trivial⟩

theorem a18739 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0468.g18739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18740 : GoodAt (mkPar 12 5) tab12 [7, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18740 ⟨trivial, a18739, trivial⟩

theorem a18741 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0468.g18741 ⟨trivial, a18740, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18742 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0468.g18742 ⟨a18741, a18738, trivial, trivial, trivial, trivial, trivial, trivial, a18735, trivial⟩

theorem a18743 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0468.g18743 ⟨a18742, a18734, trivial, trivial, a18719, trivial⟩

theorem a18744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0468.g18744 ⟨a18743, trivial, trivial⟩

theorem a18745 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0468.g18745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0468.g18746 ⟨a18745, trivial, trivial, trivial⟩

theorem a18747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0468.g18747 ⟨a18746, trivial, trivial⟩

theorem a18748 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18748 ⟨trivial, a18747, trivial⟩

theorem a18749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0468.g18749 ⟨trivial, trivial, trivial, trivial⟩

theorem a18750 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0468.g18750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18751 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0468.g18751 ⟨a18750, trivial, trivial, trivial, a18749, trivial⟩

theorem a18752 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0468.g18752 ⟨a18751, a18748, trivial⟩

theorem a18753 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18753 ⟨trivial, a18752, trivial⟩

theorem a18754 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0468.g18754 ⟨trivial, trivial, trivial⟩

theorem a18755 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0468.g18755 ⟨trivial, trivial, a18754, trivial⟩

theorem a18756 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0468.g18756 ⟨trivial, a18755, trivial⟩

theorem a18757 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0468.g18757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18758 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0468.g18758 ⟨a18757, a18756, trivial, trivial, trivial, trivial, trivial⟩

theorem a18759 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0468.g18759 ⟨a18758, a18753, trivial, trivial⟩

theorem a18760 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0469.g18760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0469.g18761 ⟨a18760, trivial, trivial, trivial, trivial⟩

theorem a18762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0469.g18762 ⟨a18761, trivial, trivial⟩

theorem a18763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0469.g18763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18764 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0469.g18764 ⟨a18763, a18762, trivial⟩

theorem a18765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18765 ⟨trivial, trivial, trivial, trivial⟩

theorem a18766 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0469.g18766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18767 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0469.g18767 ⟨a18766, trivial, trivial, trivial, a18765, trivial⟩

theorem a18768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0469.g18768 ⟨a18767, a18764, trivial⟩

theorem a18769 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18769 ⟨trivial, a18768, trivial⟩

theorem a18770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18770 ⟨trivial, trivial, trivial, trivial⟩

theorem a18771 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18771 ⟨trivial, trivial, trivial, trivial⟩

theorem a18772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18772 ⟨trivial, trivial, trivial, trivial⟩

theorem a18773 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18773 ⟨trivial, a18772, trivial⟩

theorem a18774 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0469.g18774 ⟨trivial, a18773, a18771, trivial⟩

theorem a18775 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18775 ⟨trivial, a18774, trivial⟩

theorem a18776 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0469.g18776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18777 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0469.g18777 ⟨a18776, a18775, trivial, trivial, trivial, a18770, trivial⟩

theorem a18778 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0469.g18778 ⟨a18777, a18769, trivial, trivial⟩

theorem a18779 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18779 ⟨trivial, a18778, trivial⟩

theorem a18780 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0469.g18780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0469.g18781 ⟨a18780, trivial, trivial⟩

theorem a18782 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18782 ⟨trivial, a18781, trivial⟩

theorem a18783 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0469.g18783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0469.g18784 ⟨a18783, trivial, a18782, trivial⟩

theorem a18785 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18785 ⟨trivial, a18784, trivial⟩

theorem a18786 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0469.g18786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18787 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0469.g18787 ⟨a18786, a18785, trivial, trivial, trivial⟩

theorem a18788 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18788 ⟨trivial, trivial, trivial, trivial⟩

theorem a18789 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0469.g18789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18790 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0469.g18790 ⟨a18789, a18788, trivial, trivial⟩

theorem a18791 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18791 ⟨trivial, trivial, trivial, trivial⟩

theorem a18792 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18792 ⟨trivial, trivial, trivial, trivial⟩

theorem a18793 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18793 ⟨trivial, a18792, trivial⟩

theorem a18794 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0469.g18794 ⟨trivial, a18793, a18791, trivial⟩

theorem a18795 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0469.g18795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18796 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0469.g18796 ⟨trivial, trivial, trivial, trivial⟩

theorem a18797 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0469.g18797 ⟨trivial, trivial, a18796, trivial, trivial, trivial, a18795, trivial⟩

theorem a18798 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0469.g18798 ⟨a18797, trivial, a18794, a18790, trivial⟩

theorem a18799 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0469.g18799 ⟨trivial, a18798, trivial⟩

theorem a18800 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0470.g18800 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18801 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0470.g18801 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18802 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18802 ⟨trivial, a18801, trivial⟩

theorem a18803 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0470.g18803 ⟨trivial, a18802, trivial, trivial, trivial, trivial, a18800, trivial⟩

theorem a18804 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0470.g18804 ⟨a18803, a18799, trivial, trivial, trivial⟩

theorem a18805 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0470.g18805 ⟨a18804, trivial⟩

theorem a18806 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18806 ⟨trivial, a18805, trivial⟩

theorem a18807 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0470.g18807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0470.g18808 ⟨a18807, trivial, trivial⟩

theorem a18809 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18809 ⟨trivial, a18808, trivial⟩

theorem a18810 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0470.g18810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0470.g18811 ⟨a18810, trivial, a18809, trivial⟩

theorem a18812 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18812 ⟨trivial, a18811, trivial⟩

theorem a18813 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0470.g18813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18814 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0470.g18814 ⟨a18813, a18812, trivial, trivial, trivial⟩

theorem a18815 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18815 ⟨trivial, a18814, trivial⟩

theorem a18816 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0470.g18816 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18817 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0470.g18817 ⟨trivial, trivial, trivial, trivial⟩

theorem a18818 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0470.g18818 ⟨trivial, trivial, trivial, trivial⟩

theorem a18819 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0470.g18819 ⟨trivial, trivial, a18818, a18817, trivial⟩

theorem a18820 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18820 ⟨trivial, a18819, trivial⟩

theorem a18821 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0470.g18821 ⟨trivial, a18820, trivial, trivial, trivial, trivial⟩

theorem a18822 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0470.g18822 ⟨a18821, trivial⟩

theorem a18823 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0470.g18823 ⟨trivial, a18822, trivial, trivial, trivial, a18816, trivial⟩

theorem a18824 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0470.g18824 ⟨a18823, a18815, a18806, trivial, trivial, a18787, trivial⟩

theorem a18825 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0470.g18825 ⟨a18824, a18779, trivial, trivial, a18759, trivial⟩

theorem a18826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0470.g18826 ⟨a18825, trivial, trivial, a18744, trivial⟩

theorem a18827 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0470.g18827 ⟨a18826, a18713, trivial⟩

theorem a18828 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0470.g18828 ⟨trivial, trivial, trivial, trivial⟩

theorem a18829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0470.g18829 ⟨trivial, trivial, trivial, trivial⟩

theorem a18830 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18830 ⟨trivial, a18829, trivial⟩

theorem a18831 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0470.g18831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18832 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0470.g18832 ⟨a18831, a18830, trivial, a18828, trivial⟩

theorem a18833 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0470.g18833 ⟨a18832, trivial⟩

theorem a18834 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0470.g18834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18835 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0470.g18835 ⟨a18834, trivial⟩

theorem a18836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0470.g18836 ⟨a18835, a18833, trivial, trivial, trivial⟩

theorem a18837 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0470.g18837 ⟨a18836, trivial, trivial⟩

theorem a18838 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0470.g18838 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18839 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0470.g18839 ⟨trivial, a18838, trivial⟩

theorem a18840 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0471.g18840 ⟨trivial, a18839, trivial, trivial, trivial⟩

theorem a18841 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0471.g18841 ⟨a18840, trivial⟩

theorem a18842 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0471.g18842 ⟨trivial, a18841, trivial, trivial, trivial, trivial⟩

theorem a18843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0471.g18843 ⟨a18842, trivial, trivial, trivial⟩

theorem a18844 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0471.g18844 ⟨a18843, a18837, trivial⟩

theorem a18845 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18845 ⟨trivial, a18844, trivial⟩

theorem a18846 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0471.g18846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18847 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0471.g18847 ⟨a18846, trivial, trivial, trivial, trivial⟩

theorem a18848 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0471.g18848 ⟨a18847, a18845, trivial⟩

theorem a18849 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0471.g18849 ⟨trivial, trivial, trivial, trivial⟩

theorem a18850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18850 ⟨trivial, a18849, trivial⟩

theorem a18851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0471.g18851 ⟨trivial, a18850, trivial, trivial, trivial, trivial⟩

theorem a18852 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0471.g18852 ⟨a18851, trivial, trivial⟩

theorem a18853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18853 ⟨trivial, a18852, trivial⟩

theorem a18854 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18854 ⟨trivial, a18853, trivial⟩

theorem a18855 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0471.g18855 ⟨trivial, trivial, a18854, trivial⟩

theorem a18856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0471.g18856 ⟨trivial, trivial, trivial⟩

theorem a18857 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18857 ⟨trivial, a18856, trivial⟩

theorem a18858 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18858 ⟨trivial, a18857, trivial⟩

theorem a18859 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18859 ⟨trivial, a18858, trivial⟩

theorem a18860 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0471.g18860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18861 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0471.g18861 ⟨a18860, a18859, trivial, trivial, a18855, trivial⟩

theorem a18862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0471.g18862 ⟨a18861, a18848, trivial⟩

theorem a18863 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0471.g18863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18864 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0471.g18864 ⟨a18863, trivial, trivial, trivial, trivial⟩

theorem a18865 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0471.g18865 ⟨a18864, trivial⟩

theorem a18866 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0471.g18866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18867 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0471.g18867 ⟨a18866, trivial⟩

theorem a18868 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0471.g18868 ⟨a18867, a18865, trivial, trivial, trivial⟩

theorem a18869 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0471.g18869 ⟨a18868, trivial, trivial⟩

theorem a18870 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0471.g18870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18871 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0471.g18871 ⟨a18870, trivial⟩

theorem a18872 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0471.g18872 ⟨trivial, a18871, trivial, trivial, trivial, trivial⟩

theorem a18873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0471.g18873 ⟨a18872, trivial, trivial, trivial⟩

theorem a18874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0471.g18874 ⟨a18873, a18869, trivial⟩

theorem a18875 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0471.g18875 ⟨trivial, trivial, trivial, trivial⟩

theorem a18876 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0471.g18876 ⟨trivial, a18875, trivial⟩

theorem a18877 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0471.g18877 ⟨trivial, a18876, trivial, trivial, trivial, trivial, trivial⟩

theorem a18878 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0471.g18878 ⟨a18877, trivial, trivial, trivial⟩

theorem a18879 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0471.g18879 ⟨a18878, a18874, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
