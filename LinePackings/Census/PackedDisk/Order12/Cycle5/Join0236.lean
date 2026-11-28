module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0944
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0945
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0946
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0947
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0235

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a37760 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0944.g37760 ⟨a37759, trivial, trivial⟩

theorem a37761 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0944.g37761 ⟨trivial, trivial, trivial⟩

theorem a37762 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37762 ⟨trivial, a37761, trivial⟩

theorem a37763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0944.g37763 ⟨trivial, a37762, trivial, trivial⟩

theorem a37764 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0944.g37764 ⟨trivial, trivial, trivial, trivial⟩

theorem a37765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37765 ⟨trivial, a37764, trivial⟩

theorem a37766 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37766 ⟨trivial, a37765, trivial⟩

theorem a37767 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0944.g37767 ⟨trivial, a37766, trivial, trivial⟩

theorem a37768 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37768 ⟨trivial, a37767, trivial⟩

theorem a37769 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0944.g37769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37770 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0944.g37770 ⟨a37769, a37768, trivial, trivial, a37763, trivial⟩

theorem a37771 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0944.g37771 ⟨a37770, a37760, trivial⟩

theorem a37772 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37772 ⟨trivial, a37771, trivial⟩

theorem a37773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0944.g37773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37774 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0944.g37774 ⟨a37773, trivial, trivial⟩

theorem a37775 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0944.g37775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37776 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0944.g37776 ⟨a37775, trivial, a37774, trivial⟩

theorem a37777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0944.g37777 ⟨trivial, trivial, trivial⟩

theorem a37778 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37778 ⟨trivial, a37777, trivial⟩

theorem a37779 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0944.g37779 ⟨trivial, a37778, trivial, trivial⟩

theorem a37780 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37780 ⟨trivial, a37779, trivial⟩

theorem a37781 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0944.g37781 ⟨trivial, trivial, a37780, trivial⟩

theorem a37782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0944.g37782 ⟨trivial, trivial, trivial, trivial⟩

theorem a37783 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0944.g37783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0944.g37784 ⟨a37783, a37782, trivial, trivial⟩

theorem a37785 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0944.g37785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37786 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0944.g37786 ⟨a37785, a37784, trivial⟩

theorem a37787 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37787 ⟨trivial, a37786, trivial⟩

theorem a37788 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0944.g37788 ⟨trivial, trivial, trivial, trivial⟩

theorem a37789 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37789 ⟨trivial, a37788, trivial⟩

theorem a37790 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0944.g37790 ⟨trivial, a37789, trivial, trivial, trivial, trivial, trivial⟩

theorem a37791 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0944.g37791 ⟨a37790, a37787, trivial, trivial⟩

theorem a37792 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0944.g37792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37793 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0944.g37793 ⟨a37792, trivial, trivial, trivial⟩

theorem a37794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37794 ⟨trivial, a37793, trivial⟩

theorem a37795 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37795 ⟨trivial, a37794, trivial⟩

theorem a37796 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0944.g37796 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0944.g37797 ⟨a37796, a37795, trivial, trivial⟩

theorem a37798 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0944.g37798 ⟨trivial, a37797, trivial⟩

theorem a37799 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0944.g37799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37800 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0945.g37800 ⟨a37799, a37798, a37791, trivial⟩

theorem a37801 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37801 ⟨trivial, a37800, trivial⟩

theorem a37802 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0945.g37802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37803 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0945.g37803 ⟨trivial, trivial, trivial, trivial⟩

theorem a37804 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0945.g37804 ⟨a37803, trivial⟩

theorem a37805 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0945.g37805 ⟨trivial, a37804, trivial, trivial, trivial⟩

theorem a37806 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0945.g37806 ⟨trivial, trivial, trivial, trivial⟩

theorem a37807 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0945.g37807 ⟨trivial, trivial, a37806, trivial⟩

theorem a37808 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0945.g37808 ⟨trivial, trivial, trivial, trivial⟩

theorem a37809 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37809 ⟨trivial, a37808, trivial⟩

theorem a37810 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37810 ⟨trivial, a37809, trivial⟩

theorem a37811 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0945.g37811 ⟨trivial, a37810, trivial, trivial, trivial⟩

theorem a37812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0945.g37812 ⟨trivial, trivial, trivial⟩

theorem a37813 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37813 ⟨trivial, a37812, trivial⟩

theorem a37814 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0945.g37814 ⟨trivial, a37813, trivial, trivial, trivial⟩

theorem a37815 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37815 ⟨trivial, a37814, trivial⟩

theorem a37816 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0945.g37816 ⟨trivial, a37815, trivial, a37811, trivial⟩

theorem a37817 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37817 ⟨trivial, a37816, trivial⟩

theorem a37818 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0945.g37818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37819 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0945.g37819 ⟨a37818, trivial⟩

theorem a37820 : GoodAt (mkPar 12 5) tab12 [7, 5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0945.g37820 ⟨a37819, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37821 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block0945.g37821 ⟨a37820, a37817, a37807, trivial, a37805, trivial, trivial, a37802, trivial⟩

theorem a37822 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0945.g37822 ⟨a37821, a37801, a37781, trivial, trivial, a37776, trivial⟩

theorem a37823 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0945.g37823 ⟨a37822, a37772, trivial, trivial, a37747, trivial⟩

theorem a37824 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0945.g37824 ⟨a37823, a37724, trivial⟩

theorem a37825 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0945.g37825 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37826 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37826 ⟨trivial, a37825, trivial⟩

theorem a37827 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37827 ⟨trivial, a37826, trivial⟩

theorem a37828 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0945.g37828 ⟨trivial, a37827, trivial, trivial, trivial, trivial, trivial⟩

theorem a37829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0945.g37829 ⟨a37828, trivial, trivial, trivial⟩

theorem a37830 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37830 ⟨trivial, a37829, trivial⟩

theorem a37831 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0945.g37831 ⟨trivial, trivial, a37830, trivial⟩

theorem a37832 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0945.g37832 ⟨trivial, trivial, trivial, trivial⟩

theorem a37833 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0945.g37833 ⟨trivial, trivial, a37832, trivial⟩

theorem a37834 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37834 ⟨trivial, a37833, trivial⟩

theorem a37835 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0945.g37835 ⟨trivial, a37834, trivial, trivial, trivial, trivial, trivial⟩

theorem a37836 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0945.g37836 ⟨a37835, a37831, trivial⟩

theorem a37837 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0945.g37837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37838 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0945.g37838 ⟨a37837, trivial, trivial, trivial⟩

theorem a37839 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0945.g37839 ⟨trivial, a37838, trivial⟩

theorem a37840 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0946.g37840 ⟨trivial, trivial, trivial⟩

theorem a37841 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0946.g37841 ⟨trivial, a37840, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0946.g37842 ⟨a37841, a37839, trivial, trivial, trivial⟩

theorem a37843 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0946.g37843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37844 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0946.g37844 ⟨a37843, trivial, trivial, trivial⟩

theorem a37845 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0946.g37845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37846 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0946.g37846 ⟨a37845, trivial, trivial, trivial⟩

theorem a37847 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37847 ⟨trivial, a37846, trivial⟩

theorem a37848 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0946.g37848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37849 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0946.g37849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a37848, trivial⟩

theorem a37850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0946.g37850 ⟨a37849, a37847, trivial, a37844, trivial⟩

theorem a37851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37851 ⟨trivial, a37850, trivial⟩

theorem a37852 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0946.g37852 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37853 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0946.g37853 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37854 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37854 ⟨trivial, a37853, trivial⟩

theorem a37855 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0946.g37855 ⟨trivial, a37854, trivial, trivial, trivial, trivial, a37852, trivial⟩

theorem a37856 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0946.g37856 ⟨a37855, a37851, a37842, trivial⟩

theorem a37857 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0946.g37857 ⟨a37856, trivial⟩

theorem a37858 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0946.g37858 ⟨trivial, trivial, trivial, trivial⟩

theorem a37859 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0946.g37859 ⟨a37858, trivial⟩

theorem a37860 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0946.g37860 ⟨a37859, a37857, trivial⟩

theorem a37861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0946.g37861 ⟨trivial, trivial, trivial⟩

theorem a37862 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0946.g37862 ⟨trivial, trivial, trivial, trivial⟩

theorem a37863 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37863 ⟨trivial, a37862, trivial⟩

theorem a37864 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0946.g37864 ⟨trivial, a37863, trivial, trivial, trivial, trivial, trivial⟩

theorem a37865 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0946.g37865 ⟨a37864, trivial, a37861, trivial⟩

theorem a37866 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0946.g37866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37867 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0946.g37867 ⟨trivial, trivial, trivial, trivial⟩

theorem a37868 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0946.g37868 ⟨trivial, trivial, trivial, trivial⟩

theorem a37869 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37869 ⟨trivial, a37868, trivial⟩

theorem a37870 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0946.g37870 ⟨trivial, a37869, trivial, a37867, trivial⟩

theorem a37871 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37871 ⟨trivial, a37870, trivial⟩

theorem a37872 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0946.g37872 ⟨trivial, a37871, trivial, trivial, trivial, a37866, trivial⟩

theorem a37873 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0946.g37873 ⟨a37872, a37865, trivial⟩

theorem a37874 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37874 ⟨trivial, a37873, trivial⟩

theorem a37875 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0946.g37875 ⟨trivial, trivial, trivial⟩

theorem a37876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0946.g37876 ⟨trivial, trivial, a37875, trivial⟩

theorem a37877 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0946.g37877 ⟨trivial, a37876, trivial⟩

theorem a37878 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0946.g37878 ⟨trivial, a37877, trivial, trivial⟩

theorem a37879 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0946.g37879 ⟨trivial, trivial, trivial, trivial⟩

theorem a37880 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37880 ⟨trivial, a37879, trivial⟩

theorem a37881 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0947.g37881 ⟨trivial, a37880, trivial, trivial, trivial⟩

theorem a37882 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0947.g37882 ⟨trivial, trivial, trivial, trivial⟩

theorem a37883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0947.g37883 ⟨trivial, trivial, trivial, trivial⟩

theorem a37884 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37884 ⟨trivial, a37883, trivial⟩

theorem a37885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0947.g37885 ⟨trivial, a37884, trivial, a37882, trivial⟩

theorem a37886 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37886 ⟨trivial, a37885, trivial⟩

theorem a37887 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0947.g37887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37888 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0947.g37888 ⟨a37887, a37886, a37881, trivial⟩

theorem a37889 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0947.g37889 ⟨a37888, trivial⟩

theorem a37890 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0947.g37890 ⟨trivial, a37889, trivial, trivial, trivial, a37878, trivial⟩

theorem a37891 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0947.g37891 ⟨a37890, a37874, a37860, trivial, trivial, a37836, trivial⟩

theorem a37892 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0947.g37892 ⟨a37891, trivial, trivial⟩

theorem a37893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0947.g37893 ⟨a37892, trivial, trivial⟩

theorem a37894 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0947.g37894 ⟨trivial, trivial, trivial⟩

theorem a37895 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37895 ⟨trivial, a37894, trivial⟩

theorem a37896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0947.g37896 ⟨trivial, a37895, trivial, trivial, trivial⟩

theorem a37897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0947.g37897 ⟨a37896, trivial, trivial⟩

theorem a37898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0947.g37898 ⟨trivial, trivial, trivial⟩

theorem a37899 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37899 ⟨trivial, a37898, trivial⟩

theorem a37900 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0947.g37900 ⟨trivial, a37899, trivial, trivial⟩

theorem a37901 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0947.g37901 ⟨trivial, trivial, trivial⟩

theorem a37902 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37902 ⟨trivial, a37901, trivial⟩

theorem a37903 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0947.g37903 ⟨trivial, a37902, trivial, trivial⟩

theorem a37904 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37904 ⟨trivial, a37903, trivial⟩

theorem a37905 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0947.g37905 ⟨trivial, trivial, trivial, trivial⟩

theorem a37906 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0947.g37906 ⟨trivial, trivial, a37905, trivial, trivial⟩

theorem a37907 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37907 ⟨trivial, a37906, trivial⟩

theorem a37908 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0947.g37908 ⟨trivial, a37907, trivial, trivial, trivial⟩

theorem a37909 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0947.g37909 ⟨a37908, trivial⟩

theorem a37910 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0947.g37910 ⟨trivial, a37909, trivial⟩

theorem a37911 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0947.g37911 ⟨trivial, trivial, a37910, trivial, trivial, trivial, trivial, trivial⟩

theorem a37912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0947.g37912 ⟨a37911, a37904, trivial, trivial, a37900, trivial⟩

theorem a37913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0947.g37913 ⟨a37912, trivial, trivial, a37897, trivial⟩

theorem a37914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0947.g37914 ⟨a37913, a37893, trivial⟩

theorem a37915 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0947.g37915 ⟨trivial, trivial, trivial⟩

theorem a37916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0947.g37916 ⟨trivial, trivial, trivial⟩

theorem a37917 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0947.g37917 ⟨trivial, trivial, a37916, trivial⟩

theorem a37918 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0947.g37918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37919 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0947.g37919 ⟨a37918, a37917, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
