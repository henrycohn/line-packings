module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0544
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0545
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0546
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0547
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0135

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a21760 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21760 ⟨trivial, a21759, trivial⟩

theorem a21761 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0544.g21761 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21762 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0544.g21762 ⟨trivial, trivial, a21761, trivial⟩

theorem a21763 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0544.g21763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21764 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21764 ⟨trivial, a21763, trivial⟩

theorem a21765 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0544.g21765 ⟨trivial, a21764, trivial, trivial, trivial, trivial, a21762, trivial⟩

theorem a21766 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0544.g21766 ⟨a21765, a21760, trivial, trivial, trivial, a21753, trivial⟩

theorem a21767 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0544.g21767 ⟨a21766, a21746, trivial, trivial⟩

theorem a21768 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0544.g21768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21769 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0544.g21769 ⟨a21768, trivial, trivial, trivial⟩

theorem a21770 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0544.g21770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21771 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0544.g21771 ⟨a21770, a21769, trivial⟩

theorem a21772 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21772 ⟨trivial, a21771, trivial⟩

theorem a21773 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0544.g21773 ⟨trivial, trivial, trivial, trivial⟩

theorem a21774 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0544.g21774 ⟨trivial, trivial, trivial, trivial⟩

theorem a21775 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21775 ⟨trivial, a21774, trivial⟩

theorem a21776 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0544.g21776 ⟨trivial, a21775, trivial, trivial, trivial, trivial, trivial, a21773, trivial⟩

theorem a21777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0544.g21777 ⟨a21776, a21772, trivial, trivial, trivial⟩

theorem a21778 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0544.g21778 ⟨trivial, trivial, trivial, trivial⟩

theorem a21779 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0544.g21779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21780 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0544.g21780 ⟨a21779, trivial, a21778, trivial⟩

theorem a21781 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21781 ⟨trivial, a21780, trivial⟩

theorem a21782 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0544.g21782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21783 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0544.g21783 ⟨a21782, a21781, trivial, trivial, trivial⟩

theorem a21784 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21784 ⟨trivial, a21783, trivial⟩

theorem a21785 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0544.g21785 ⟨trivial, trivial, trivial⟩

theorem a21786 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0544.g21786 ⟨trivial, a21785, trivial, trivial, trivial, trivial⟩

theorem a21787 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0544.g21787 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21788 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21788 ⟨trivial, a21787, trivial⟩

theorem a21789 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0544.g21789 ⟨trivial, a21788, trivial, trivial, trivial, trivial, a21786, trivial⟩

theorem a21790 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0544.g21790 ⟨a21789, a21784, trivial, trivial, a21777, trivial⟩

theorem a21791 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0544.g21791 ⟨a21790, a21767, trivial⟩

theorem a21792 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0544.g21792 ⟨trivial, trivial, trivial, trivial⟩

theorem a21793 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21793 ⟨trivial, a21792, trivial⟩

theorem a21794 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21794 ⟨trivial, a21793, trivial⟩

theorem a21795 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0544.g21795 ⟨a21794, a21791, trivial⟩

theorem a21796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0544.g21796 ⟨trivial, trivial, trivial, trivial⟩

theorem a21797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0544.g21797 ⟨trivial, a21796, trivial⟩

theorem a21798 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0544.g21798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21799 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0544.g21799 ⟨a21798, a21797, trivial, trivial⟩

theorem a21800 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0545.g21800 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21801 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0545.g21801 ⟨a21800, a21799, trivial⟩

theorem a21802 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21802 ⟨trivial, a21801, trivial⟩

theorem a21803 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0545.g21803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21804 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21804 ⟨trivial, a21803, trivial⟩

theorem a21805 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0545.g21805 ⟨trivial, trivial, trivial, trivial⟩

theorem a21806 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21806 ⟨trivial, a21805, trivial⟩

theorem a21807 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0545.g21807 ⟨trivial, a21806, trivial, trivial, trivial, trivial, a21804, trivial⟩

theorem a21808 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0545.g21808 ⟨a21807, a21802, trivial, trivial⟩

theorem a21809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0545.g21809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21810 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0545.g21810 ⟨a21809, trivial, trivial⟩

theorem a21811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21811 ⟨trivial, a21810, trivial⟩

theorem a21812 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21812 ⟨trivial, a21811, trivial⟩

theorem a21813 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0545.g21813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21814 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0545.g21814 ⟨a21813, a21812, trivial, trivial⟩

theorem a21815 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21815 ⟨trivial, a21814, trivial⟩

theorem a21816 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0545.g21816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21817 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0545.g21817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21816, trivial⟩

theorem a21818 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0545.g21818 ⟨a21817, a21815, trivial, a21808, trivial⟩

theorem a21819 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0545.g21819 ⟨trivial, trivial, trivial, trivial⟩

theorem a21820 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0545.g21820 ⟨a21819, trivial, trivial⟩

theorem a21821 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21821 ⟨trivial, a21820, trivial⟩

theorem a21822 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0545.g21822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0545.g21823 ⟨a21822, trivial, trivial, trivial, trivial⟩

theorem a21824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0545.g21824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21825 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0545.g21825 ⟨trivial, trivial, trivial, trivial, trivial, a21824, trivial⟩

theorem a21826 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0545.g21826 ⟨a21825, a21823, trivial⟩

theorem a21827 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21827 ⟨trivial, a21826, trivial⟩

theorem a21828 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0545.g21828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21829 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21829 ⟨trivial, a21828, trivial⟩

theorem a21830 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0545.g21830 ⟨trivial, trivial, trivial, trivial⟩

theorem a21831 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21831 ⟨trivial, a21830, trivial⟩

theorem a21832 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0545.g21832 ⟨trivial, a21831, trivial, trivial, trivial, trivial, a21829, trivial⟩

theorem a21833 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0545.g21833 ⟨a21832, a21827, trivial, trivial, trivial⟩

theorem a21834 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0545.g21834 ⟨trivial, trivial, trivial, trivial⟩

theorem a21835 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0545.g21835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21836 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0545.g21836 ⟨a21835, a21834, trivial⟩

theorem a21837 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0545.g21837 ⟨trivial, a21836, trivial⟩

theorem a21838 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0545.g21838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0545.g21839 ⟨a21838, a21837, trivial, trivial, trivial⟩

theorem a21840 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21840 ⟨trivial, a21839, trivial⟩

theorem a21841 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0546.g21841 ⟨trivial, trivial, trivial⟩

theorem a21842 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21842 ⟨trivial, a21841, trivial⟩

theorem a21843 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0546.g21843 ⟨trivial, a21842, trivial, trivial, trivial, trivial⟩

theorem a21844 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0546.g21844 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21845 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21845 ⟨trivial, a21844, trivial⟩

theorem a21846 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0546.g21846 ⟨trivial, a21845, trivial, trivial, trivial, a21843, trivial⟩

theorem a21847 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0546.g21847 ⟨a21846, a21840, a21833, trivial⟩

theorem a21848 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0546.g21848 ⟨trivial, trivial, trivial⟩

theorem a21849 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0546.g21849 ⟨a21848, a21847, trivial⟩

theorem a21850 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0546.g21850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21851 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21851 ⟨trivial, a21850, trivial⟩

theorem a21852 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21852 ⟨trivial, a21851, trivial⟩

theorem a21853 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0546.g21853 ⟨trivial, a21852, trivial, trivial, trivial⟩

theorem a21854 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0546.g21854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21855 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21855 ⟨trivial, a21854, trivial⟩

theorem a21856 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0546.g21856 ⟨trivial, a21855, trivial, trivial, a21853, trivial⟩

theorem a21857 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0546.g21857 ⟨trivial, trivial, trivial, trivial⟩

theorem a21858 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21858 ⟨trivial, a21857, trivial⟩

theorem a21859 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0546.g21859 ⟨trivial, a21858, trivial, trivial, trivial, trivial⟩

theorem a21860 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0546.g21860 ⟨trivial, trivial, trivial, trivial⟩

theorem a21861 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21861 ⟨trivial, a21860, trivial⟩

theorem a21862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0546.g21862 ⟨trivial, a21861, trivial, trivial, trivial, trivial⟩

theorem a21863 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21863 ⟨trivial, a21862, trivial⟩

theorem a21864 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0546.g21864 ⟨trivial, a21863, trivial, a21859, trivial⟩

theorem a21865 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21865 ⟨trivial, a21864, trivial⟩

theorem a21866 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0546.g21866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21867 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0546.g21867 ⟨a21866, trivial⟩

theorem a21868 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0546.g21868 ⟨a21867, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21869 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0546.g21869 ⟨a21868, a21865, trivial, trivial, trivial, trivial, trivial, a21856, trivial⟩

theorem a21870 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0546.g21870 ⟨a21869, a21849, trivial, a21821, trivial, trivial, trivial, a21818, trivial⟩

theorem a21871 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0546.g21871 ⟨a21870, a21795, a21732, trivial, trivial, a21728, trivial⟩

theorem a21872 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0546.g21872 ⟨a21871, trivial, trivial⟩

theorem a21873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0546.g21873 ⟨trivial, trivial, trivial, trivial⟩

theorem a21874 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0546.g21874 ⟨trivial, trivial, trivial, trivial⟩

theorem a21875 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21875 ⟨trivial, a21874, trivial⟩

theorem a21876 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0546.g21876 ⟨trivial, a21875, trivial⟩

theorem a21877 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0546.g21877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21878 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0546.g21878 ⟨a21877, a21876, trivial, trivial, trivial, a21873, trivial⟩

theorem a21879 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0546.g21879 ⟨a21878, trivial, trivial⟩

theorem a21880 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21880 ⟨trivial, a21879, trivial⟩

theorem a21881 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0547.g21881 ⟨a21880, a21872, trivial⟩

theorem a21882 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0547.g21882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21883 ⟨trivial, a21882, trivial⟩

theorem a21884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0547.g21884 ⟨trivial, trivial, trivial, trivial, trivial, a21883, trivial⟩

theorem a21885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0547.g21885 ⟨a21884, trivial, trivial⟩

theorem a21886 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0547.g21886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0547.g21887 ⟨a21886, trivial, a21885, trivial⟩

theorem a21888 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0547.g21888 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21889 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0547.g21889 ⟨trivial, trivial, a21888, trivial⟩

theorem a21890 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0547.g21890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21891 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21891 ⟨trivial, a21890, trivial⟩

theorem a21892 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0547.g21892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21893 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0547.g21893 ⟨a21892, a21891, trivial, trivial, trivial⟩

theorem a21894 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0547.g21894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0547.g21895 ⟨a21894, a21893, trivial⟩

theorem a21896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21896 ⟨trivial, a21895, trivial⟩

theorem a21897 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0547.g21897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21898 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21898 ⟨trivial, a21897, trivial⟩

theorem a21899 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0547.g21899 ⟨trivial, trivial, trivial, trivial⟩

theorem a21900 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21900 ⟨trivial, a21899, trivial⟩

theorem a21901 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0547.g21901 ⟨trivial, a21900, trivial, trivial, trivial, a21898, trivial⟩

theorem a21902 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0547.g21902 ⟨a21901, a21896, trivial, trivial⟩

theorem a21903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0547.g21903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21904 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0547.g21904 ⟨trivial, trivial, trivial, trivial, a21903, trivial⟩

theorem a21905 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0547.g21905 ⟨a21904, a21902, trivial⟩

theorem a21906 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21906 ⟨trivial, a21905, trivial⟩

theorem a21907 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0547.g21907 ⟨trivial, trivial, trivial⟩

theorem a21908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21908 ⟨trivial, a21907, trivial⟩

theorem a21909 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0547.g21909 ⟨trivial, a21908, trivial, trivial⟩

theorem a21910 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0547.g21910 ⟨trivial, trivial, trivial, a21909, trivial⟩

theorem a21911 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0547.g21911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21912 ⟨trivial, a21911, trivial⟩

theorem a21913 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21913 ⟨trivial, a21912, trivial⟩

theorem a21914 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0547.g21914 ⟨trivial, a21913, trivial, trivial, trivial⟩

theorem a21915 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0547.g21915 ⟨trivial, trivial, a21914, trivial⟩

theorem a21916 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0547.g21916 ⟨trivial, a21915, trivial⟩

theorem a21917 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0547.g21917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21918 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0547.g21918 ⟨a21917, a21916, trivial, trivial, trivial, trivial, trivial, trivial, a21910, trivial⟩

theorem a21919 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0547.g21919 ⟨a21918, a21906, a21889, trivial, trivial, a21887, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
