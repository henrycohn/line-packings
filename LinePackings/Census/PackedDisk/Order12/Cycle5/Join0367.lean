module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1468
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1469
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1470
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1471
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0366

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a58720 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1468.g58720 ⟨a58719, a58713, a58700, a58697, trivial, trivial, a58692, trivial⟩

theorem a58721 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1468.g58721 ⟨a58720, a58684, a58600, trivial, trivial⟩

theorem a58722 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1468.g58722 ⟨trivial, trivial, trivial⟩

theorem a58723 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1468.g58723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1468.g58724 ⟨a58723, a58722, trivial⟩

theorem a58725 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1468.g58725 ⟨trivial, trivial, trivial, trivial⟩

theorem a58726 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58726 ⟨trivial, a58725, trivial⟩

theorem a58727 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58727 ⟨trivial, a58726, trivial⟩

theorem a58728 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1468.g58728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58729 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1468.g58729 ⟨a58728, trivial, trivial⟩

theorem a58730 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58730 ⟨trivial, a58729, trivial⟩

theorem a58731 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1468.g58731 ⟨trivial, trivial, trivial, trivial⟩

theorem a58732 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1468.g58732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a58731, trivial⟩

theorem a58733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1468.g58733 ⟨a58732, a58730, a58727, trivial, trivial, a58724, trivial⟩

theorem a58734 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1468.g58734 ⟨a58733, trivial, trivial⟩

theorem a58735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1468.g58735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1468.g58736 ⟨a58735, trivial, trivial⟩

theorem a58737 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58737 ⟨trivial, a58736, trivial⟩

theorem a58738 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1468.g58738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58739 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1468.g58739 ⟨a58738, a58737, trivial, trivial⟩

theorem a58740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1468.g58740 ⟨trivial, trivial, trivial⟩

theorem a58741 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58741 ⟨trivial, a58740, trivial⟩

theorem a58742 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1468.g58742 ⟨trivial, a58741, trivial, trivial⟩

theorem a58743 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58743 ⟨trivial, a58742, trivial⟩

theorem a58744 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1468.g58744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1468.g58745 ⟨a58744, a58743, trivial, trivial, a58739, trivial⟩

theorem a58746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1468.g58746 ⟨a58745, a58734, trivial⟩

theorem a58747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58747 ⟨trivial, a58746, trivial⟩

theorem a58748 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1468.g58748 ⟨trivial, trivial, trivial, trivial⟩

theorem a58749 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1468.g58749 ⟨a58748, a58747, trivial⟩

theorem a58750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1468.g58750 ⟨trivial, trivial, trivial, trivial⟩

theorem a58751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58751 ⟨trivial, a58750, trivial⟩

theorem a58752 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58752 ⟨trivial, a58751, trivial⟩

theorem a58753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1468.g58753 ⟨trivial, trivial, trivial, trivial⟩

theorem a58754 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1468.g58754 ⟨trivial, trivial, trivial, trivial, trivial, a58753, trivial⟩

theorem a58755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1468.g58755 ⟨a58754, a58752, trivial⟩

theorem a58756 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1468.g58756 ⟨trivial, trivial, trivial, trivial⟩

theorem a58757 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1468.g58757 ⟨trivial, trivial, a58756, trivial⟩

theorem a58758 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1468.g58758 ⟨trivial, a58757, trivial⟩

theorem a58759 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1468.g58759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58760 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1469.g58760 ⟨a58759, trivial, trivial⟩

theorem a58761 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1469.g58761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58762 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1469.g58762 ⟨a58761, trivial, trivial⟩

theorem a58763 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58763 ⟨trivial, a58762, trivial⟩

theorem a58764 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1469.g58764 ⟨trivial, a58763, a58760, trivial⟩

theorem a58765 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1469.g58765 ⟨trivial, trivial, trivial, trivial⟩

theorem a58766 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1469.g58766 ⟨trivial, trivial, trivial, trivial⟩

theorem a58767 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 222 Block1469.g58767 ⟨trivial, trivial, a58766, trivial, trivial, trivial, trivial, a58765, trivial⟩

theorem a58768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1469.g58768 ⟨a58767, a58764, a58758, trivial, trivial, a58755, trivial⟩

theorem a58769 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1469.g58769 ⟨a58768, trivial, trivial⟩

theorem a58770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1469.g58770 ⟨trivial, trivial, trivial⟩

theorem a58771 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1469.g58771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1469.g58772 ⟨a58771, a58770, trivial⟩

theorem a58773 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58773 ⟨trivial, a58772, trivial⟩

theorem a58774 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1469.g58774 ⟨trivial, trivial, trivial, trivial⟩

theorem a58775 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58775 ⟨trivial, a58774, trivial⟩

theorem a58776 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1469.g58776 ⟨trivial, a58775, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1469.g58777 ⟨a58776, a58773, trivial, trivial⟩

theorem a58778 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1469.g58778 ⟨trivial, trivial, trivial⟩

theorem a58779 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58779 ⟨trivial, a58778, trivial⟩

theorem a58780 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1469.g58780 ⟨trivial, a58779, trivial, trivial⟩

theorem a58781 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1469.g58781 ⟨trivial, trivial, trivial⟩

theorem a58782 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58782 ⟨trivial, a58781, trivial⟩

theorem a58783 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1469.g58783 ⟨trivial, a58782, trivial, trivial⟩

theorem a58784 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58784 ⟨trivial, a58783, trivial⟩

theorem a58785 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1469.g58785 ⟨trivial, a58784, a58780, trivial⟩

theorem a58786 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1469.g58786 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58787 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1469.g58787 ⟨trivial, trivial, trivial, trivial⟩

theorem a58788 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 222 Block1469.g58788 ⟨trivial, trivial, a58787, trivial, trivial, trivial, trivial, a58786, trivial⟩

theorem a58789 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1469.g58789 ⟨a58788, trivial, a58785, trivial, trivial, a58777, trivial⟩

theorem a58790 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1469.g58790 ⟨a58789, a58769, trivial⟩

theorem a58791 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58791 ⟨trivial, a58790, trivial⟩

theorem a58792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1469.g58792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58793 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1469.g58793 ⟨a58792, trivial, trivial⟩

theorem a58794 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1469.g58794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58795 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1469.g58795 ⟨a58794, trivial, a58793, trivial⟩

theorem a58796 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1469.g58796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1469.g58797 ⟨a58796, trivial, trivial⟩

theorem a58798 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1469.g58798 ⟨trivial, a58797, trivial⟩

theorem a58799 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1469.g58799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58800 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1470.g58800 ⟨a58799, a58798, trivial, trivial⟩

theorem a58801 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1470.g58801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58802 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1470.g58802 ⟨a58801, trivial, trivial, trivial⟩

theorem a58803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58803 ⟨trivial, a58802, trivial⟩

theorem a58804 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1470.g58804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58805 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1470.g58805 ⟨a58804, a58803, a58800, trivial⟩

theorem a58806 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58806 ⟨trivial, a58805, trivial⟩

theorem a58807 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58807 ⟨trivial, a58806, trivial⟩

theorem a58808 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1470.g58808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58809 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1470.g58809 ⟨a58808, trivial, trivial⟩

theorem a58810 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1470.g58810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58811 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1470.g58811 ⟨a58810, trivial, a58809, trivial⟩

theorem a58812 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58812 ⟨trivial, a58811, trivial⟩

theorem a58813 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1470.g58813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58814 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58814 ⟨trivial, a58813, trivial⟩

theorem a58815 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58815 ⟨trivial, a58814, trivial⟩

theorem a58816 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1470.g58816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58817 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58817 ⟨trivial, a58816, trivial⟩

theorem a58818 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 319 Block1470.g58818 ⟨trivial, a58817, a58815, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58819 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1470.g58819 ⟨a58818, a58812, a58807, trivial, trivial, trivial, a58795, trivial⟩

theorem a58820 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1470.g58820 ⟨a58819, a58791, a58749, trivial, trivial⟩

theorem a58821 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1470.g58821 ⟨trivial, trivial, trivial⟩

theorem a58822 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1470.g58822 ⟨a58821, trivial⟩

theorem a58823 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1470.g58823 ⟨trivial, a58822, trivial, trivial, trivial⟩

theorem a58824 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58824 ⟨trivial, a58823, trivial⟩

theorem a58825 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1470.g58825 ⟨a58824, a58820, trivial⟩

theorem a58826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1470.g58826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58827 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1470.g58827 ⟨trivial, trivial, trivial, a58826, trivial⟩

theorem a58828 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1470.g58828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58829 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1470.g58829 ⟨a58828, trivial, trivial⟩

theorem a58830 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58830 ⟨trivial, a58829, trivial⟩

theorem a58831 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58831 ⟨trivial, a58830, trivial⟩

theorem a58832 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1470.g58832 ⟨trivial, a58831, trivial, trivial, trivial⟩

theorem a58833 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1470.g58833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58834 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1470.g58834 ⟨a58833, trivial, trivial⟩

theorem a58835 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1470.g58835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58836 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1470.g58836 ⟨a58835, a58834, trivial⟩

theorem a58837 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1470.g58837 ⟨trivial, a58836, trivial⟩

theorem a58838 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1470.g58838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58839 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 495 Block1470.g58839 ⟨trivial, trivial, trivial, trivial, a58838, trivial, trivial, trivial, trivial, trivial⟩

theorem a58840 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1471.g58840 ⟨a58839, a58837, a58832, a58827, trivial, trivial⟩

theorem a58841 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1471.g58841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58842 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1471.g58842 ⟨trivial, trivial, a58841, trivial⟩

theorem a58843 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1471.g58843 ⟨trivial, trivial, trivial, trivial⟩

theorem a58844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1471.g58844 ⟨trivial, trivial, trivial⟩

theorem a58845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1471.g58845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a58844, trivial⟩

theorem a58846 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1471.g58846 ⟨a58845, trivial, trivial⟩

theorem a58847 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1471.g58847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58848 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1471.g58848 ⟨a58847, trivial, a58846, trivial⟩

theorem a58849 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58849 ⟨trivial, a58848, trivial⟩

theorem a58850 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1471.g58850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58851 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58851 ⟨trivial, a58850, trivial⟩

theorem a58852 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1471.g58852 ⟨trivial, a58851, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58853 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 5 Block1471.g58853 ⟨a58852, a58849, trivial, a58843, trivial, trivial⟩

theorem a58854 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58854 ⟨trivial, a58853, trivial⟩

theorem a58855 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1471.g58855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58856 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1471.g58856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58857 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58857 ⟨trivial, a58856, trivial⟩

theorem a58858 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1471.g58858 ⟨trivial, a58857, trivial, trivial, trivial, trivial, trivial, a58855, trivial⟩

theorem a58859 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1471.g58859 ⟨a58858, a58854, a58842, trivial, trivial, a58840, trivial⟩

theorem a58860 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1471.g58860 ⟨a58859, a58825, a58721, trivial⟩

theorem a58861 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1471.g58861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58862 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1471.g58862 ⟨a58861, trivial, trivial⟩

theorem a58863 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58863 ⟨trivial, a58862, trivial⟩

theorem a58864 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58864 ⟨trivial, a58863, trivial⟩

theorem a58865 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1471.g58865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58866 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1471.g58866 ⟨a58865, a58864, trivial, trivial, trivial⟩

theorem a58867 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1471.g58867 ⟨trivial, trivial, trivial⟩

theorem a58868 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58868 ⟨trivial, a58867, trivial⟩

theorem a58869 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1471.g58869 ⟨trivial, a58868, trivial, trivial, trivial⟩

theorem a58870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1471.g58870 ⟨trivial, a58869, trivial⟩

theorem a58871 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1471.g58871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58872 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1471.g58872 ⟨a58871, a58870, a58866, trivial⟩

theorem a58873 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1471.g58873 ⟨a58872, trivial⟩

theorem a58874 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1471.g58874 ⟨a58873, a58860, trivial⟩

theorem a58875 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1471.g58875 ⟨trivial, trivial, trivial⟩

theorem a58876 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1471.g58876 ⟨trivial, trivial, a58875, trivial⟩

theorem a58877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1471.g58877 ⟨trivial, trivial, trivial⟩

theorem a58878 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1471.g58878 ⟨trivial, trivial, trivial⟩

theorem a58879 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1471.g58879 ⟨trivial, a58878, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
