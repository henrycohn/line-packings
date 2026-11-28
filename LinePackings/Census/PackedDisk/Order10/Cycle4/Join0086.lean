module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0344
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0345
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0346
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0347
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0056
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0064
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0070
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0077
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0079
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0080
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0083
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0084
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0085

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a13760 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0344.g13760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13761 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0344.g13761 ⟨a13760, a13759, trivial, a13758, trivial⟩

theorem a13762 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0344.g13762 ⟨trivial, a13761, trivial⟩

theorem a13763 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0344.g13763 ⟨trivial, trivial, trivial⟩

theorem a13764 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0344.g13764 ⟨trivial, a13763, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13765 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0344.g13765 ⟨a13764, a13762, a13757, a13750, a13749, trivial⟩

theorem a13766 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0344.g13766 ⟨trivial, a13765, trivial⟩

theorem a13767 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0344.g13767 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13768 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 7, 5, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0344.g13768 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13769 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 5, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13769 ⟨a13768, trivial⟩

theorem a13770 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0344.g13770 ⟨a13769, trivial, trivial, trivial, trivial, trivial⟩

theorem a13771 : GoodAt (mkPar 10 4) tab10 [7, 5, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13771 ⟨a13770, trivial⟩

theorem a13772 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0344.g13772 ⟨a13771, trivial, trivial, trivial, trivial, trivial, trivial, a13767, trivial⟩

theorem a13773 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0344.g13773 ⟨a13772, a13766, a13743, a13741, trivial, a13740, trivial⟩

theorem a13774 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0344.g13774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13775 : GoodAt (mkPar 10 4) tab10 [1, 5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13775 ⟨a13774, trivial⟩

theorem a13776 : GoodAt (mkPar 10 4) tab10 [5, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0344.g13776 ⟨a13775, a13773, trivial⟩

theorem a13777 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0344.g13777 ⟨trivial, trivial, trivial, trivial⟩

theorem a13778 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13778 ⟨a13777, trivial⟩

theorem a13779 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0344.g13779 ⟨a13778, trivial, trivial, trivial, trivial, trivial⟩

theorem a13780 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0344.g13780 ⟨trivial, trivial, trivial⟩

theorem a13781 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0344.g13781 ⟨trivial, a13780, trivial, trivial, trivial, trivial⟩

theorem a13782 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13782 ⟨a13781, trivial⟩

theorem a13783 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0344.g13783 ⟨a13782, trivial, trivial, trivial, trivial, a13779, trivial⟩

theorem a13784 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0344.g13784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13785 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13785 ⟨a13784, trivial⟩

theorem a13786 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0344.g13786 ⟨a13785, trivial, trivial, trivial, trivial, trivial⟩

theorem a13787 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0344.g13787 ⟨trivial, trivial, trivial⟩

theorem a13788 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0344.g13788 ⟨trivial, a13787, trivial, trivial, trivial, trivial⟩

theorem a13789 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13789 ⟨a13788, trivial⟩

theorem a13790 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0344.g13790 ⟨a13789, trivial, trivial, trivial, trivial, a13786, trivial⟩

theorem a13791 : GoodAt (mkPar 10 4) tab10 [5, 6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0344.g13791 ⟨a13790, trivial⟩

theorem a13792 : GoodAt (mkPar 10 4) tab10 [6, 6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0344.g13792 ⟨a13791, trivial, trivial, trivial, trivial, a13783, trivial⟩

theorem a13793 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0344.g13793 ⟨a13792, a13776, trivial, a13724, trivial, trivial, a13715, trivial⟩

theorem a13794 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0344.g13794 ⟨a13793, a13683, a13501, a13496, trivial, trivial, a13460, trivial⟩

theorem a13795 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0344.g13795 ⟨a13794, a13342, a12847, a12840, trivial, trivial, a12783, trivial⟩

theorem a13796 : GoodAt (mkPar 10 4) tab10 [2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0344.g13796 ⟨a13795, a12366, a11331, trivial, trivial, a11320, trivial⟩

theorem a13797 : GoodAt (mkPar 10 4) tab10 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block0344.g13797 ⟨a13796, a10240, a8985, trivial⟩

theorem a13798 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1] :=
  good_split _ _ 300 _ 2 3 Block0344.g13798 ⟨trivial, trivial, trivial⟩

theorem a13799 : GoodAt (mkPar 10 4) tab10 [1, 1, 1] :=
  good_split _ _ 300 _ 3 6 Block0344.g13799 ⟨trivial, trivial, a13798, trivial⟩

theorem a13800 : GoodAt (mkPar 10 4) tab10 [1, 1] :=
  good_split _ _ 300 _ 2 1 Block0345.g13800 ⟨a13799, trivial, trivial⟩

theorem a13801 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0345.g13801 ⟨trivial, trivial, trivial, trivial⟩

theorem a13802 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0345.g13802 ⟨trivial, trivial, a13801, trivial⟩

theorem a13803 : GoodAt (mkPar 10 4) tab10 [0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0345.g13803 ⟨a13802, trivial⟩

theorem a13804 : GoodAt (mkPar 10 4) tab10 [2, 1] :=
  good_split _ _ 300 _ 1 0 Block0345.g13804 ⟨a13803, trivial⟩

theorem a13805 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0345.g13805 ⟨trivial, trivial, trivial, trivial⟩

theorem a13806 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0345.g13806 ⟨a13805, trivial, trivial⟩

theorem a13807 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0345.g13807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13808 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0345.g13808 ⟨a13807, trivial, trivial, trivial⟩

theorem a13809 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13810 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13811 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0345.g13811 ⟨a13810, trivial, trivial, a13809, trivial⟩

theorem a13812 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0345.g13812 ⟨a13811, trivial, trivial, a13808, trivial⟩

theorem a13813 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0345.g13813 ⟨a13812, a13806, trivial⟩

theorem a13814 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0345.g13814 ⟨trivial, trivial, trivial⟩

theorem a13815 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0345.g13815 ⟨a13814, a13813, trivial⟩

theorem a13816 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13817 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0345.g13817 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13818 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0345.g13818 ⟨trivial, trivial, trivial, trivial, a13817, trivial⟩

theorem a13819 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0345.g13819 ⟨a13818, trivial, a13816, trivial⟩

theorem a13820 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0345.g13820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13821 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0345.g13821 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13822 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0345.g13822 ⟨trivial, a13821, trivial⟩

theorem a13823 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0345.g13823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13824 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0345.g13824 ⟨a13823, a13822, trivial, a13820, trivial⟩

theorem a13825 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13826 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0345.g13826 ⟨trivial, a13825, trivial⟩

theorem a13827 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0345.g13827 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13828 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0345.g13828 ⟨trivial, trivial, trivial, trivial, trivial, a13827, trivial⟩

theorem a13829 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0345.g13829 ⟨a13828, a13826, trivial, trivial, a13824, trivial⟩

theorem a13830 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0345.g13830 ⟨a13829, a13819, trivial⟩

theorem a13831 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13832 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0345.g13832 ⟨a13831, trivial, trivial, trivial⟩

theorem a13833 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0345.g13833 ⟨trivial, trivial, trivial⟩

theorem a13834 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13835 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0345.g13835 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13836 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0345.g13836 ⟨a13835, trivial, trivial, trivial, a13834, trivial⟩

theorem a13837 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0345.g13837 ⟨a13836, a13833, a13832, trivial⟩

theorem a13838 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0345.g13838 ⟨trivial, a13837, trivial⟩

theorem a13839 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0345.g13839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13840 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0346.g13840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13841 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0346.g13841 ⟨trivial, a13840, trivial⟩

theorem a13842 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0346.g13842 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13843 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0346.g13843 ⟨trivial, trivial, trivial, trivial, trivial, a13842, trivial⟩

theorem a13844 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0346.g13844 ⟨a13843, a13841, a13839, trivial⟩

theorem a13845 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0346.g13845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13846 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0346.g13846 ⟨a13845, trivial, trivial, trivial, trivial⟩

theorem a13847 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0346.g13847 ⟨trivial, a13846, trivial⟩

theorem a13848 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0346.g13848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13849 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0346.g13849 ⟨trivial, trivial, trivial, trivial, a13848, trivial⟩

theorem a13850 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0346.g13850 ⟨a13849, a13847, trivial, trivial, a13844, trivial⟩

theorem a13851 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0346.g13851 ⟨a13850, a13838, trivial, trivial, a13830, trivial⟩

theorem a13852 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0346.g13852 ⟨a13851, a13815, trivial, trivial⟩

theorem a13853 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0346.g13853 ⟨trivial, trivial, trivial⟩

theorem a13854 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0346.g13854 ⟨trivial, a13853, trivial, trivial⟩

theorem a13855 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0346.g13855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13856 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0346.g13856 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13857 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0346.g13857 ⟨trivial, trivial, trivial, trivial, a13856, trivial⟩

theorem a13858 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0346.g13858 ⟨a13857, a13855, trivial⟩

theorem a13859 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0346.g13859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13860 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0346.g13860 ⟨a13859, trivial, trivial, trivial⟩

theorem a13861 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0346.g13861 ⟨trivial, trivial, trivial, trivial⟩

theorem a13862 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0346.g13862 ⟨trivial, a13861, trivial⟩

theorem a13863 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0346.g13863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13864 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0346.g13864 ⟨trivial, trivial, trivial, trivial, trivial, a13863, trivial⟩

theorem a13865 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0346.g13865 ⟨a13864, a13862, trivial, trivial, a13860, trivial⟩

theorem a13866 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0346.g13866 ⟨a13865, a13858, trivial⟩

theorem a13867 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0346.g13867 ⟨trivial, trivial, trivial⟩

theorem a13868 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0346.g13868 ⟨a13867, a13866, trivial⟩

theorem a13869 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0346.g13869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13870 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0346.g13870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13871 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0346.g13871 ⟨a13870, a13869, trivial⟩

theorem a13872 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0346.g13872 ⟨trivial, trivial, trivial, trivial⟩

theorem a13873 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0346.g13873 ⟨trivial, trivial, trivial, trivial, trivial, a13872, trivial⟩

theorem a13874 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0346.g13874 ⟨a13873, trivial, a13871, trivial⟩

theorem a13875 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0346.g13875 ⟨trivial, trivial, trivial, trivial⟩

theorem a13876 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0346.g13876 ⟨trivial, trivial, trivial, trivial⟩

theorem a13877 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0346.g13877 ⟨trivial, trivial, trivial, trivial⟩

theorem a13878 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0346.g13878 ⟨trivial, a13877, trivial⟩

theorem a13879 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0346.g13879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13880 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0347.g13880 ⟨trivial, trivial, trivial, trivial, trivial, a13879, trivial⟩

theorem a13881 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0347.g13881 ⟨a13880, a13878, a13876, trivial⟩

theorem a13882 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13882 ⟨trivial, a13881, trivial⟩

theorem a13883 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0347.g13883 ⟨trivial, trivial, trivial, trivial⟩

theorem a13884 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0347.g13884 ⟨trivial, trivial, trivial, a13883, trivial⟩

theorem a13885 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0347.g13885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13886 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13886 ⟨trivial, a13885, trivial⟩

theorem a13887 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0347.g13887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13888 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0347.g13888 ⟨a13887, a13886, trivial, trivial, trivial, trivial, a13884, trivial⟩

theorem a13889 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block0347.g13889 ⟨a13888, a13882, trivial, a13875, trivial, trivial, a13874, trivial⟩

theorem a13890 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0347.g13890 ⟨a13889, a13868, a13854, trivial, trivial⟩

theorem a13891 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0347.g13891 ⟨trivial, trivial, trivial⟩

theorem a13892 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0347.g13892 ⟨trivial, trivial, trivial, trivial⟩

theorem a13893 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0347.g13893 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13894 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0347.g13894 ⟨a13893, trivial, trivial, trivial, a13892, trivial⟩

theorem a13895 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0347.g13895 ⟨a13894, trivial, a13891, trivial⟩

theorem a13896 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13896 ⟨trivial, a13895, trivial⟩

theorem a13897 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0347.g13897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13898 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0347.g13898 ⟨a13897, trivial, trivial, trivial, trivial⟩

theorem a13899 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0347.g13899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13900 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0347.g13900 ⟨a13899, trivial, trivial, trivial, trivial⟩

theorem a13901 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13901 ⟨trivial, a13900, trivial⟩

theorem a13902 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0347.g13902 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13903 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0347.g13903 ⟨trivial, trivial, trivial⟩

theorem a13904 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0347.g13904 ⟨trivial, a13903, trivial, trivial, trivial, a13902, trivial⟩

theorem a13905 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0347.g13905 ⟨a13904, a13901, trivial, trivial, trivial, a13898, trivial⟩

theorem a13906 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0347.g13906 ⟨a13905, a13896, trivial, trivial, trivial⟩

theorem a13907 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0347.g13907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13908 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13908 ⟨trivial, a13907, trivial⟩

theorem a13909 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0347.g13909 ⟨a13908, a13906, trivial⟩

theorem a13910 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0347.g13910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13911 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0347.g13911 ⟨trivial, trivial, trivial, trivial⟩

theorem a13912 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0347.g13912 ⟨trivial, trivial, trivial, trivial⟩

theorem a13913 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0347.g13913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13914 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0347.g13914 ⟨a13913, trivial, a13912, trivial⟩

theorem a13915 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13915 ⟨trivial, a13914, trivial⟩

theorem a13916 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0347.g13916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13917 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0347.g13917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13918 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0347.g13918 ⟨trivial, a13917, trivial⟩

theorem a13919 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0347.g13919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
