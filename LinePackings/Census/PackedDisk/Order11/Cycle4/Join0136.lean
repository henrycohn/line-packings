module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0544
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0545
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0546
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0547
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0130
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0131
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0132
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0133
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0134
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0135

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a21760 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0544.g21760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21761 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0544.g21761 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21762 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21762 ⟨trivial, a21761, trivial⟩

theorem a21763 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0544.g21763 ⟨trivial, a21762, trivial, trivial⟩

theorem a21764 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0544.g21764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21765 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21765 ⟨trivial, a21764, trivial⟩

theorem a21766 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0544.g21766 ⟨trivial, a21765, a21763, trivial, trivial, a21760, trivial⟩

theorem a21767 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0544.g21767 ⟨a21766, a21759, a21755, trivial⟩

theorem a21768 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21768 ⟨trivial, a21767, trivial⟩

theorem a21769 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0544.g21769 ⟨trivial, trivial, trivial, trivial⟩

theorem a21770 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0544.g21770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21771 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21771 ⟨trivial, a21770, trivial⟩

theorem a21772 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0544.g21772 ⟨trivial, a21771, trivial, trivial, trivial⟩

theorem a21773 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21773 ⟨trivial, a21772, trivial⟩

theorem a21774 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0544.g21774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21775 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0544.g21775 ⟨a21774, a21773, trivial, trivial, trivial, a21769, trivial⟩

theorem a21776 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0544.g21776 ⟨a21775, a21768, a21752, a21751, trivial⟩

theorem a21777 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0544.g21777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21778 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0544.g21778 ⟨a21777, trivial⟩

theorem a21779 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0544.g21779 ⟨a21778, a21776, trivial⟩

theorem a21780 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0544.g21780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21781 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0544.g21781 ⟨a21780, trivial⟩

theorem a21782 : GoodAt (mkPar 11 4) tab11 [1, 4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0544.g21782 ⟨trivial, a21781, trivial, trivial⟩

theorem a21783 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0544.g21783 ⟨a21782, a21779, trivial⟩

theorem a21784 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0544.g21784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21785 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21785 ⟨trivial, a21784, trivial⟩

theorem a21786 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0544.g21786 ⟨trivial, a21785, trivial, trivial, trivial, trivial⟩

theorem a21787 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0544.g21787 ⟨a21786, trivial, trivial⟩

theorem a21788 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0544.g21788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21789 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21789 ⟨trivial, a21788, trivial⟩

theorem a21790 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0544.g21790 ⟨trivial, a21789, trivial, trivial, trivial⟩

theorem a21791 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0544.g21791 ⟨trivial, a21790, trivial⟩

theorem a21792 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0544.g21792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21793 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0544.g21793 ⟨a21792, a21791, trivial, trivial, trivial, trivial⟩

theorem a21794 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0544.g21794 ⟨a21793, trivial, a21787, trivial⟩

theorem a21795 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0544.g21795 ⟨trivial, trivial, trivial⟩

theorem a21796 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0544.g21796 ⟨trivial, trivial, a21795, trivial⟩

theorem a21797 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0544.g21797 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21798 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0544.g21798 ⟨a21797, trivial, trivial, trivial⟩

theorem a21799 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0544.g21799 ⟨trivial, trivial, trivial, trivial⟩

theorem a21800 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21800 ⟨trivial, a21799, trivial⟩

theorem a21801 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21801 ⟨trivial, a21800, trivial⟩

theorem a21802 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21802 ⟨trivial, trivial, trivial, trivial⟩

theorem a21803 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 55 Block0545.g21803 ⟨trivial, trivial, a21802, trivial, trivial, trivial, trivial⟩

theorem a21804 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0545.g21804 ⟨a21803, a21801, a21798, trivial⟩

theorem a21805 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0545.g21805 ⟨trivial, trivial, trivial⟩

theorem a21806 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0545.g21806 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21807 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0545.g21807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21808 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0545.g21808 ⟨a21807, a21806, trivial⟩

theorem a21809 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21809 ⟨trivial, a21808, trivial⟩

theorem a21810 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0545.g21810 ⟨trivial, a21809, a21805, trivial⟩

theorem a21811 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21811 ⟨trivial, trivial, trivial, trivial⟩

theorem a21812 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0545.g21812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21813 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21813 ⟨trivial, a21812, trivial⟩

theorem a21814 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0545.g21814 ⟨trivial, a21813, trivial, trivial⟩

theorem a21815 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0545.g21815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21816 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21816 ⟨trivial, a21815, trivial⟩

theorem a21817 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0545.g21817 ⟨trivial, a21816, a21814, trivial, trivial, a21811, trivial⟩

theorem a21818 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0545.g21818 ⟨a21817, a21810, a21804, trivial⟩

theorem a21819 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21819 ⟨trivial, a21818, trivial⟩

theorem a21820 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21820 ⟨trivial, trivial, trivial, trivial⟩

theorem a21821 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21821 ⟨trivial, trivial, trivial, trivial⟩

theorem a21822 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21822 ⟨trivial, trivial, trivial, trivial⟩

theorem a21823 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21823 ⟨trivial, a21822, trivial⟩

theorem a21824 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0545.g21824 ⟨trivial, a21823, trivial, a21821, trivial⟩

theorem a21825 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21825 ⟨trivial, a21824, trivial⟩

theorem a21826 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0545.g21826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21827 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0545.g21827 ⟨a21826, a21825, trivial, trivial, trivial, a21820, trivial⟩

theorem a21828 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0545.g21828 ⟨a21827, a21819, a21796, a21794, trivial⟩

theorem a21829 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0545.g21829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21830 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21830 ⟨trivial, a21829, trivial⟩

theorem a21831 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0545.g21831 ⟨a21830, a21828, trivial⟩

theorem a21832 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0545.g21832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21833 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21833 ⟨trivial, trivial, trivial, trivial⟩

theorem a21834 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0545.g21834 ⟨trivial, trivial, trivial, trivial⟩

theorem a21835 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21835 ⟨trivial, a21834, trivial⟩

theorem a21836 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0545.g21836 ⟨trivial, a21835, trivial, trivial⟩

theorem a21837 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0545.g21837 ⟨trivial, a21836, trivial, a21833, trivial⟩

theorem a21838 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0545.g21838 ⟨trivial, a21837, trivial⟩

theorem a21839 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0545.g21839 ⟨trivial, a21838, trivial, trivial, a21832, trivial⟩

theorem a21840 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0546.g21840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21841 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0546.g21841 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21842 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0546.g21842 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21843 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21843 ⟨trivial, a21842, trivial⟩

theorem a21844 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0546.g21844 ⟨trivial, a21843, trivial, trivial⟩

theorem a21845 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0546.g21845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21846 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0546.g21846 ⟨a21845, a21844, trivial, a21841, trivial⟩

theorem a21847 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21847 ⟨trivial, a21846, trivial⟩

theorem a21848 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0546.g21848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21849 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0546.g21849 ⟨a21848, a21847, trivial, trivial, a21840, trivial⟩

theorem a21850 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0546.g21850 ⟨a21849, trivial⟩

theorem a21851 : GoodAt (mkPar 11 4) tab11 [4, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21851 ⟨trivial, a21850, trivial⟩

theorem a21852 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0546.g21852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21853 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0546.g21853 ⟨trivial, trivial, trivial, trivial⟩

theorem a21854 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0546.g21854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21855 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0546.g21855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21856 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21856 ⟨trivial, a21855, trivial⟩

theorem a21857 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0546.g21857 ⟨trivial, a21856, trivial, trivial⟩

theorem a21858 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0546.g21858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21859 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0546.g21859 ⟨a21858, a21857, trivial, a21854, trivial⟩

theorem a21860 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21860 ⟨trivial, a21859, trivial⟩

theorem a21861 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0546.g21861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21862 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0546.g21862 ⟨a21861, a21860, a21853, trivial, a21852, trivial⟩

theorem a21863 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21863 ⟨trivial, a21862, trivial⟩

theorem a21864 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0546.g21864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21865 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0546.g21865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21866 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0546.g21866 ⟨a21865, trivial⟩

theorem a21867 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0546.g21867 ⟨a21866, trivial, trivial, trivial, trivial, trivial⟩

theorem a21868 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0546.g21868 ⟨a21867, trivial⟩

theorem a21869 : GoodAt (mkPar 11 4) tab11 [6, 6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0546.g21869 ⟨a21868, trivial, trivial, trivial, trivial, a21864, trivial⟩

theorem a21870 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0546.g21870 ⟨a21869, a21863, a21851, trivial, trivial, trivial, a21839, trivial⟩

theorem a21871 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0546.g21871 ⟨a21870, a21831, a21783, trivial, trivial, trivial, a21745, trivial⟩

theorem a21872 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0546.g21872 ⟨a21871, a21711, a21582, trivial, trivial, trivial, a21505, trivial⟩

theorem a21873 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0546.g21873 ⟨a21872, a21409, a21200, trivial, a21113, trivial⟩

theorem a21874 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0546.g21874 ⟨a21873, a20823, trivial⟩

theorem a21875 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0546.g21875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21876 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0546.g21876 ⟨a21875, trivial, trivial, trivial, trivial⟩

theorem a21877 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0546.g21877 ⟨trivial, a21876, trivial⟩

theorem a21878 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0546.g21878 ⟨trivial, a21877, trivial, trivial, trivial⟩

theorem a21879 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0546.g21879 ⟨a21878, trivial⟩

theorem a21880 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21880 ⟨trivial, a21879, trivial⟩

theorem a21881 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0547.g21881 ⟨trivial, trivial, trivial⟩

theorem a21882 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21882 ⟨a21881, trivial⟩

theorem a21883 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0547.g21883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21884 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0547.g21884 ⟨a21883, a21882, a21880, trivial, trivial⟩

theorem a21885 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21885 ⟨a21884, trivial⟩

theorem a21886 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21886 ⟨a21885, trivial⟩

theorem a21887 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0547.g21887 ⟨trivial, trivial, trivial⟩

theorem a21888 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0547.g21888 ⟨trivial, trivial, a21887, trivial⟩

theorem a21889 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0547.g21889 ⟨trivial, trivial, trivial, trivial⟩

theorem a21890 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21890 ⟨trivial, a21889, trivial⟩

theorem a21891 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21891 ⟨trivial, a21890, trivial⟩

theorem a21892 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0547.g21892 ⟨trivial, trivial, trivial⟩

theorem a21893 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21893 ⟨trivial, a21892, trivial⟩

theorem a21894 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0547.g21894 ⟨trivial, a21893, trivial, trivial⟩

theorem a21895 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21895 ⟨a21894, trivial⟩

theorem a21896 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0547.g21896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21897 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21897 ⟨a21896, trivial⟩

theorem a21898 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21898 ⟨trivial, a21897, trivial⟩

theorem a21899 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0547.g21899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21900 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21900 ⟨a21899, trivial⟩

theorem a21901 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 19 Block0547.g21901 ⟨trivial, a21900, a21898, trivial, trivial, trivial⟩

theorem a21902 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0547.g21902 ⟨a21901, a21895, a21891, trivial, a21888, trivial⟩

theorem a21903 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0547.g21903 ⟨a21902, trivial, trivial⟩

theorem a21904 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0547.g21904 ⟨a21903, a21886, trivial⟩

theorem a21905 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0547.g21905 ⟨trivial, trivial, trivial⟩

theorem a21906 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0547.g21906 ⟨a21905, trivial⟩

theorem a21907 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0547.g21907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21908 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0547.g21908 ⟨a21907, trivial, trivial, trivial⟩

theorem a21909 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0547.g21909 ⟨a21908, a21906, trivial⟩

theorem a21910 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0547.g21910 ⟨trivial, trivial, trivial⟩

theorem a21911 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0547.g21911 ⟨trivial, trivial, trivial, trivial⟩

theorem a21912 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21912 ⟨trivial, a21911, trivial⟩

theorem a21913 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0547.g21913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21914 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0547.g21914 ⟨a21913, a21912, trivial, a21910, trivial⟩

theorem a21915 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0547.g21915 ⟨a21914, a21909, trivial⟩

theorem a21916 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0547.g21916 ⟨trivial, trivial, trivial, trivial⟩

theorem a21917 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0547.g21917 ⟨a21916, trivial, trivial⟩

theorem a21918 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21918 ⟨trivial, a21917, trivial⟩

theorem a21919 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0547.g21919 ⟨trivial, a21918, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
