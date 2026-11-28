module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2144
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2145
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2146
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2147
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0535

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a85760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2144.g85760 ⟨trivial, trivial, trivial, trivial⟩

theorem a85761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85761 ⟨trivial, a85760, trivial⟩

theorem a85762 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2144.g85762 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2144.g85763 ⟨a85762, a85761, trivial⟩

theorem a85764 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85764 ⟨trivial, a85763, trivial⟩

theorem a85765 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2144.g85765 ⟨trivial, trivial, trivial, trivial⟩

theorem a85766 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85766 ⟨trivial, a85765, trivial⟩

theorem a85767 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2144.g85767 ⟨trivial, a85766, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85768 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2144.g85768 ⟨a85767, a85764, trivial, trivial⟩

theorem a85769 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85769 ⟨trivial, a85768, trivial⟩

theorem a85770 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2144.g85770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85771 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2144.g85771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85772 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85772 ⟨trivial, a85771, trivial⟩

theorem a85773 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2144.g85773 ⟨trivial, a85772, trivial, trivial, trivial, trivial, a85770, trivial⟩

theorem a85774 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2144.g85774 ⟨a85773, a85769, trivial, a85759, trivial⟩

theorem a85775 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85775 ⟨trivial, a85774, trivial⟩

theorem a85776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2144.g85776 ⟨trivial, trivial, trivial⟩

theorem a85777 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85777 ⟨trivial, a85776, trivial⟩

theorem a85778 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2144.g85778 ⟨trivial, a85777, trivial, trivial⟩

theorem a85779 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2144.g85779 ⟨trivial, trivial, trivial, trivial, a85778, trivial⟩

theorem a85780 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2144.g85780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85781 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2144.g85781 ⟨trivial, trivial, a85780, trivial⟩

theorem a85782 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2144.g85782 ⟨trivial, trivial, trivial⟩

theorem a85783 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85783 ⟨trivial, a85782, trivial⟩

theorem a85784 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85784 ⟨trivial, a85783, trivial⟩

theorem a85785 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2144.g85785 ⟨trivial, a85784, trivial, trivial, trivial⟩

theorem a85786 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2144.g85786 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85787 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85787 ⟨trivial, a85786, trivial⟩

theorem a85788 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2144.g85788 ⟨trivial, a85787, trivial, trivial, a85785, trivial⟩

theorem a85789 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85789 ⟨trivial, a85788, trivial⟩

theorem a85790 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2144.g85790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85791 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block2144.g85791 ⟨a85790, a85789, a85781, trivial, trivial, trivial, trivial, trivial, a85779, trivial⟩

theorem a85792 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2144.g85792 ⟨a85791, a85775, a85746, trivial, trivial, trivial, a85738, trivial⟩

theorem a85793 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2144.g85793 ⟨a85792, a85727, a85652, a85646, trivial⟩

theorem a85794 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2144.g85794 ⟨trivial, trivial, trivial, trivial⟩

theorem a85795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2144.g85795 ⟨trivial, trivial, trivial, trivial⟩

theorem a85796 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85796 ⟨trivial, a85795, trivial⟩

theorem a85797 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2144.g85797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85798 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2144.g85798 ⟨a85797, a85796, trivial, a85794, trivial⟩

theorem a85799 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2144.g85799 ⟨trivial, a85798, trivial⟩

theorem a85800 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2145.g85800 ⟨a85799, a85793, trivial⟩

theorem a85801 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2145.g85801 ⟨trivial, trivial, trivial⟩

theorem a85802 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85802 ⟨trivial, a85801, trivial⟩

theorem a85803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2145.g85803 ⟨trivial, a85802, trivial, trivial, trivial⟩

theorem a85804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2145.g85804 ⟨a85803, trivial, trivial⟩

theorem a85805 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2145.g85805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85806 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2145.g85806 ⟨a85805, trivial, trivial⟩

theorem a85807 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85807 ⟨trivial, a85806, trivial⟩

theorem a85808 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2145.g85808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85809 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2145.g85809 ⟨a85808, a85807, trivial, a85804, trivial⟩

theorem a85810 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2145.g85810 ⟨trivial, trivial, trivial, trivial⟩

theorem a85811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2145.g85811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85812 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2145.g85812 ⟨a85811, trivial, trivial⟩

theorem a85813 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2145.g85813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85814 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2145.g85814 ⟨a85813, trivial, trivial⟩

theorem a85815 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85815 ⟨trivial, a85814, trivial⟩

theorem a85816 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2145.g85816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85817 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2145.g85817 ⟨a85816, a85815, trivial, a85812, trivial⟩

theorem a85818 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85818 ⟨trivial, a85817, trivial⟩

theorem a85819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2145.g85819 ⟨trivial, trivial, trivial, trivial⟩

theorem a85820 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85820 ⟨trivial, a85819, trivial⟩

theorem a85821 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85821 ⟨trivial, a85820, trivial⟩

theorem a85822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85822 ⟨trivial, a85821, trivial⟩

theorem a85823 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2145.g85823 ⟨trivial, a85822, trivial, trivial⟩

theorem a85824 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2145.g85824 ⟨trivial, trivial, trivial, trivial, a85823, trivial⟩

theorem a85825 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85825 ⟨trivial, a85824, trivial⟩

theorem a85826 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2145.g85826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85827 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 127 Block2145.g85827 ⟨a85826, a85825, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85828 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2145.g85828 ⟨a85827, a85818, a85810, trivial, a85809, trivial⟩

theorem a85829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2145.g85829 ⟨trivial, trivial, trivial, trivial⟩

theorem a85830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85830 ⟨trivial, a85829, trivial⟩

theorem a85831 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2145.g85831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2145.g85832 ⟨a85831, a85830, trivial, trivial⟩

theorem a85833 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2145.g85833 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2145.g85834 ⟨a85833, a85832, trivial⟩

theorem a85835 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2145.g85835 ⟨a85834, trivial⟩

theorem a85836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2145.g85836 ⟨trivial, trivial, trivial, trivial⟩

theorem a85837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2145.g85837 ⟨trivial, a85836, trivial⟩

theorem a85838 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2145.g85838 ⟨trivial, a85837, trivial, trivial⟩

theorem a85839 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2145.g85839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2146.g85840 ⟨a85839, a85838, trivial⟩

theorem a85841 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2146.g85841 ⟨a85840, trivial⟩

theorem a85842 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2146.g85842 ⟨trivial, a85841, a85835, trivial⟩

theorem a85843 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2146.g85843 ⟨trivial, trivial, a85842, trivial⟩

theorem a85844 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2146.g85844 ⟨trivial, trivial, trivial, trivial⟩

theorem a85845 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2146.g85845 ⟨trivial, trivial, a85844, trivial⟩

theorem a85846 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2146.g85846 ⟨trivial, trivial, a85845, trivial⟩

theorem a85847 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2146.g85847 ⟨trivial, trivial, trivial, trivial⟩

theorem a85848 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2146.g85848 ⟨trivial, trivial, trivial⟩

theorem a85849 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85849 ⟨trivial, a85848, trivial⟩

theorem a85850 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85850 ⟨trivial, a85849, trivial⟩

theorem a85851 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2146.g85851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85852 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2146.g85852 ⟨a85851, a85850, trivial, trivial⟩

theorem a85853 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85853 ⟨trivial, a85852, trivial⟩

theorem a85854 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2146.g85854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85855 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2146.g85855 ⟨a85854, a85853, a85847, trivial⟩

theorem a85856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2146.g85856 ⟨trivial, trivial, trivial, trivial⟩

theorem a85857 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2146.g85857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85858 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2146.g85858 ⟨a85857, a85856, trivial, trivial⟩

theorem a85859 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2146.g85859 ⟨trivial, trivial, a85858, trivial⟩

theorem a85860 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85860 ⟨trivial, a85859, trivial⟩

theorem a85861 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2146.g85861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85862 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2146.g85862 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85863 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85863 ⟨trivial, a85862, trivial⟩

theorem a85864 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2146.g85864 ⟨trivial, a85863, trivial, trivial, trivial, trivial, a85861, trivial⟩

theorem a85865 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2146.g85865 ⟨a85864, a85860, trivial, a85855, trivial⟩

theorem a85866 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2146.g85866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85867 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2146.g85867 ⟨trivial, trivial, a85866, trivial⟩

theorem a85868 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2146.g85868 ⟨a85867, trivial, a85865, trivial⟩

theorem a85869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2146.g85869 ⟨trivial, trivial, trivial⟩

theorem a85870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2146.g85870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85871 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85871 ⟨trivial, a85870, trivial⟩

theorem a85872 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85872 ⟨trivial, a85871, trivial⟩

theorem a85873 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2146.g85873 ⟨trivial, a85872, trivial⟩

theorem a85874 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2146.g85874 ⟨trivial, a85873, trivial, trivial, trivial, trivial⟩

theorem a85875 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2146.g85875 ⟨a85874, a85869, trivial, trivial⟩

theorem a85876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2146.g85876 ⟨trivial, trivial, trivial⟩

theorem a85877 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2146.g85877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2146.g85878 ⟨a85877, trivial, trivial, trivial, trivial⟩

theorem a85879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2146.g85879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85880 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2147.g85880 ⟨a85879, a85878, trivial⟩

theorem a85881 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2147.g85881 ⟨trivial, trivial, trivial, trivial⟩

theorem a85882 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2147.g85882 ⟨trivial, trivial, trivial, trivial, a85881, trivial⟩

theorem a85883 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2147.g85883 ⟨a85882, a85880, trivial⟩

theorem a85884 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85884 ⟨trivial, a85883, trivial⟩

theorem a85885 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2147.g85885 ⟨trivial, a85884, a85876, trivial⟩

theorem a85886 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2147.g85886 ⟨trivial, trivial, trivial⟩

theorem a85887 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2147.g85887 ⟨trivial, trivial, a85886, trivial⟩

theorem a85888 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2147.g85888 ⟨trivial, trivial, trivial, trivial⟩

theorem a85889 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85889 ⟨trivial, a85888, trivial⟩

theorem a85890 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2147.g85890 ⟨trivial, a85889, trivial, trivial⟩

theorem a85891 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2147.g85891 ⟨trivial, trivial, trivial⟩

theorem a85892 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85892 ⟨trivial, a85891, trivial⟩

theorem a85893 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85893 ⟨trivial, a85892, trivial⟩

theorem a85894 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2147.g85894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85895 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2147.g85895 ⟨a85894, a85893, a85890, trivial, trivial, trivial, a85887, trivial⟩

theorem a85896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2147.g85896 ⟨a85895, a85885, trivial, trivial⟩

theorem a85897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85897 ⟨trivial, a85896, trivial⟩

theorem a85898 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2147.g85898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85899 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2147.g85899 ⟨trivial, a85898, trivial, trivial⟩

theorem a85900 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2147.g85900 ⟨trivial, trivial, trivial⟩

theorem a85901 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85901 ⟨trivial, a85900, trivial⟩

theorem a85902 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85902 ⟨trivial, a85901, trivial⟩

theorem a85903 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2147.g85903 ⟨trivial, a85902, trivial, trivial, trivial⟩

theorem a85904 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85904 ⟨trivial, a85903, trivial⟩

theorem a85905 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2147.g85905 ⟨trivial, a85904, trivial, trivial, trivial, trivial, a85899, trivial⟩

theorem a85906 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2147.g85906 ⟨a85905, a85897, trivial, a85875, trivial⟩

theorem a85907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2147.g85907 ⟨trivial, trivial, trivial, trivial⟩

theorem a85908 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2147.g85908 ⟨trivial, trivial, a85907, trivial⟩

theorem a85909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2147.g85909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2147.g85910 ⟨a85909, trivial, trivial⟩

theorem a85911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85911 ⟨trivial, a85910, trivial⟩

theorem a85912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2147.g85912 ⟨trivial, trivial, trivial, trivial⟩

theorem a85913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2147.g85913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2147.g85914 ⟨a85913, a85912, trivial⟩

theorem a85915 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2147.g85915 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85916 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2147.g85916 ⟨a85915, a85914, trivial⟩

theorem a85917 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2147.g85917 ⟨trivial, a85916, trivial⟩

theorem a85918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2147.g85918 ⟨trivial, a85917, a85911, trivial⟩

theorem a85919 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2147.g85919 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
