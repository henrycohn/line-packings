module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0920
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0921
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0922
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0923
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0229

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a36800 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36800 ⟨trivial, a36799, trivial⟩

theorem a36801 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36801 ⟨trivial, a36800, trivial⟩

theorem a36802 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36802 ⟨trivial, a36801, trivial⟩

theorem a36803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0920.g36803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36804 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0920.g36804 ⟨a36803, trivial, trivial⟩

theorem a36805 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0920.g36805 ⟨trivial, trivial, a36804, trivial⟩

theorem a36806 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36806 ⟨trivial, a36805, trivial⟩

theorem a36807 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0920.g36807 ⟨trivial, trivial, trivial⟩

theorem a36808 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36808 ⟨trivial, a36807, trivial⟩

theorem a36809 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block0920.g36809 ⟨trivial, trivial, a36808, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36810 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0920.g36810 ⟨a36809, a36806, a36802, trivial, trivial, a36798, trivial⟩

theorem a36811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0920.g36811 ⟨a36810, a36795, trivial, trivial⟩

theorem a36812 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36812 ⟨trivial, a36811, trivial⟩

theorem a36813 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0920.g36813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36814 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0920.g36814 ⟨a36813, trivial, trivial, trivial, trivial⟩

theorem a36815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0920.g36815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36816 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0920.g36816 ⟨a36815, trivial, trivial⟩

theorem a36817 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0920.g36817 ⟨trivial, trivial, a36816, trivial⟩

theorem a36818 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36818 ⟨trivial, a36817, trivial⟩

theorem a36819 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0920.g36819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36820 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0920.g36820 ⟨a36819, a36818, trivial, trivial, trivial⟩

theorem a36821 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36821 ⟨trivial, a36820, trivial⟩

theorem a36822 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0920.g36822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36823 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0920.g36823 ⟨a36822, a36821, trivial, trivial, trivial, a36814, trivial⟩

theorem a36824 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0920.g36824 ⟨a36823, a36812, a36785, trivial⟩

theorem a36825 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0920.g36825 ⟨trivial, trivial, trivial, trivial⟩

theorem a36826 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36826 ⟨trivial, a36825, trivial⟩

theorem a36827 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0920.g36827 ⟨a36826, a36824, trivial⟩

theorem a36828 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0920.g36828 ⟨trivial, trivial, trivial⟩

theorem a36829 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36829 ⟨trivial, a36828, trivial⟩

theorem a36830 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0920.g36830 ⟨trivial, a36829, trivial, trivial⟩

theorem a36831 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0920.g36831 ⟨trivial, trivial, trivial⟩

theorem a36832 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36832 ⟨trivial, a36831, trivial⟩

theorem a36833 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0920.g36833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36834 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0920.g36834 ⟨a36833, a36832, trivial, trivial⟩

theorem a36835 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0920.g36835 ⟨trivial, a36834, trivial⟩

theorem a36836 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0920.g36836 ⟨trivial, a36835, trivial, a36830, trivial⟩

theorem a36837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0920.g36837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36838 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0920.g36838 ⟨a36837, trivial, trivial⟩

theorem a36839 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0920.g36839 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36840 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0921.g36840 ⟨a36839, a36838, trivial⟩

theorem a36841 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36841 ⟨trivial, a36840, trivial⟩

theorem a36842 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0921.g36842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36843 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0921.g36843 ⟨a36842, a36841, trivial, trivial, trivial⟩

theorem a36844 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0921.g36844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36845 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0921.g36845 ⟨a36844, trivial, trivial⟩

theorem a36846 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36846 ⟨trivial, a36845, trivial⟩

theorem a36847 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36847 ⟨trivial, a36846, trivial⟩

theorem a36848 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0921.g36848 ⟨trivial, a36847, trivial, trivial⟩

theorem a36849 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0921.g36849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36850 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0921.g36850 ⟨a36849, trivial, trivial⟩

theorem a36851 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0921.g36851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36852 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0921.g36852 ⟨a36851, a36850, trivial⟩

theorem a36853 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36853 ⟨trivial, a36852, trivial⟩

theorem a36854 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0921.g36854 ⟨trivial, trivial, trivial, trivial⟩

theorem a36855 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0921.g36855 ⟨trivial, trivial, a36854, trivial, trivial, trivial, trivial, trivial⟩

theorem a36856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0921.g36856 ⟨a36855, a36853, a36848, trivial, trivial⟩

theorem a36857 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36857 ⟨trivial, a36856, trivial⟩

theorem a36858 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0921.g36858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36859 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0921.g36859 ⟨a36858, a36857, trivial, a36843, trivial⟩

theorem a36860 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36860 ⟨trivial, a36859, trivial⟩

theorem a36861 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0921.g36861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36862 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0921.g36862 ⟨trivial, trivial, trivial, trivial⟩

theorem a36863 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36863 ⟨trivial, a36862, trivial⟩

theorem a36864 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0921.g36864 ⟨trivial, a36863, trivial, trivial, trivial, trivial⟩

theorem a36865 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0921.g36865 ⟨trivial, trivial, trivial, trivial⟩

theorem a36866 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36866 ⟨trivial, a36865, trivial⟩

theorem a36867 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0921.g36867 ⟨trivial, a36866, trivial, trivial⟩

theorem a36868 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0921.g36868 ⟨trivial, trivial, trivial, trivial⟩

theorem a36869 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36869 ⟨trivial, a36868, trivial⟩

theorem a36870 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block0921.g36870 ⟨trivial, a36869, a36867, trivial, trivial, trivial⟩

theorem a36871 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0921.g36871 ⟨trivial, a36870, trivial⟩

theorem a36872 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0921.g36872 ⟨trivial, a36871, trivial, trivial, a36864, trivial⟩

theorem a36873 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0921.g36873 ⟨a36872, trivial⟩

theorem a36874 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0921.g36874 ⟨trivial, a36873, trivial, trivial, trivial, a36861, trivial⟩

theorem a36875 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0921.g36875 ⟨a36874, a36860, trivial, trivial, trivial, a36836, trivial⟩

theorem a36876 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0921.g36876 ⟨a36875, a36827, trivial, trivial, a36767, trivial⟩

theorem a36877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0921.g36877 ⟨a36876, trivial, trivial, a36753, trivial⟩

theorem a36878 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0921.g36878 ⟨a36877, a36714, trivial⟩

theorem a36879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0921.g36879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36880 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0922.g36880 ⟨a36879, trivial, trivial⟩

theorem a36881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0922.g36881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0922.g36882 ⟨a36881, a36880, trivial⟩

theorem a36883 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36883 ⟨trivial, a36882, trivial⟩

theorem a36884 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36884 ⟨trivial, a36883, trivial⟩

theorem a36885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36885 ⟨trivial, trivial, trivial, trivial⟩

theorem a36886 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36886 ⟨trivial, a36885, trivial⟩

theorem a36887 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0922.g36887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36888 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0922.g36888 ⟨a36887, a36886, trivial, trivial⟩

theorem a36889 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0922.g36889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36890 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0922.g36890 ⟨a36889, a36888, trivial⟩

theorem a36891 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0922.g36891 ⟨a36890, trivial⟩

theorem a36892 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0922.g36892 ⟨trivial, a36891, trivial, trivial⟩

theorem a36893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36893 ⟨trivial, trivial, trivial, trivial⟩

theorem a36894 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0922.g36894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36895 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36895 ⟨trivial, a36894, trivial⟩

theorem a36896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0922.g36896 ⟨trivial, a36895, trivial, trivial, trivial, trivial⟩

theorem a36897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0922.g36897 ⟨a36896, a36893, trivial⟩

theorem a36898 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36898 ⟨trivial, trivial, trivial, trivial⟩

theorem a36899 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36899 ⟨trivial, a36898, trivial⟩

theorem a36900 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0922.g36900 ⟨trivial, a36899, trivial, trivial, trivial, trivial⟩

theorem a36901 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0922.g36901 ⟨a36900, a36897, trivial⟩

theorem a36902 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36902 ⟨trivial, trivial, trivial, trivial⟩

theorem a36903 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36903 ⟨trivial, trivial, trivial, trivial⟩

theorem a36904 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36904 ⟨trivial, a36903, trivial⟩

theorem a36905 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0922.g36905 ⟨trivial, a36904, trivial, trivial, a36902, trivial⟩

theorem a36906 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0922.g36906 ⟨a36905, a36901, trivial⟩

theorem a36907 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36907 ⟨trivial, a36906, trivial⟩

theorem a36908 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36908 ⟨trivial, trivial, trivial, trivial⟩

theorem a36909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36909 ⟨trivial, trivial, trivial, trivial⟩

theorem a36910 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36910 ⟨trivial, a36909, trivial⟩

theorem a36911 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0922.g36911 ⟨trivial, a36910, trivial, trivial⟩

theorem a36912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0922.g36912 ⟨trivial, trivial, trivial, trivial⟩

theorem a36913 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36913 ⟨trivial, a36912, trivial⟩

theorem a36914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0922.g36914 ⟨trivial, a36913, trivial, trivial⟩

theorem a36915 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0922.g36915 ⟨trivial, a36914, trivial⟩

theorem a36916 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0922.g36916 ⟨trivial, a36915, a36911, trivial⟩

theorem a36917 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0922.g36917 ⟨a36916, trivial⟩

theorem a36918 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0922.g36918 ⟨trivial, a36917, trivial, trivial, trivial, trivial, a36908, trivial⟩

theorem a36919 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0922.g36919 ⟨a36918, a36907, a36892, trivial, trivial, a36884, trivial⟩

theorem a36920 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0923.g36920 ⟨a36919, trivial, trivial⟩

theorem a36921 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0923.g36921 ⟨a36920, trivial, trivial⟩

theorem a36922 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36922 ⟨trivial, trivial, trivial⟩

theorem a36923 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36923 ⟨trivial, a36922, trivial⟩

theorem a36924 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0923.g36924 ⟨trivial, trivial, a36923, trivial⟩

theorem a36925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36925 ⟨trivial, trivial, trivial⟩

theorem a36926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0923.g36926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36927 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0923.g36927 ⟨a36926, a36925, trivial⟩

theorem a36928 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36928 ⟨trivial, a36927, trivial⟩

theorem a36929 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36929 ⟨trivial, a36928, trivial⟩

theorem a36930 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36930 ⟨trivial, a36929, trivial⟩

theorem a36931 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0923.g36931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36932 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0923.g36932 ⟨a36931, a36930, trivial, trivial, a36924, trivial⟩

theorem a36933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0923.g36933 ⟨a36932, trivial, trivial⟩

theorem a36934 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36934 ⟨trivial, trivial, trivial⟩

theorem a36935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0923.g36935 ⟨trivial, trivial, a36934, trivial⟩

theorem a36936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36936 ⟨trivial, trivial, trivial⟩

theorem a36937 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36937 ⟨trivial, a36936, trivial⟩

theorem a36938 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36938 ⟨trivial, a36937, trivial⟩

theorem a36939 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36939 ⟨trivial, a36938, trivial⟩

theorem a36940 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0923.g36940 ⟨trivial, trivial, trivial, trivial⟩

theorem a36941 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36941 ⟨trivial, a36940, trivial⟩

theorem a36942 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0923.g36942 ⟨trivial, a36941, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36943 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0923.g36943 ⟨a36942, a36939, trivial, trivial, a36935, trivial⟩

theorem a36944 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0923.g36944 ⟨a36943, trivial, trivial⟩

theorem a36945 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36945 ⟨trivial, a36944, trivial⟩

theorem a36946 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36946 ⟨trivial, trivial, trivial⟩

theorem a36947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36947 ⟨trivial, a36946, trivial⟩

theorem a36948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36948 ⟨trivial, a36947, trivial⟩

theorem a36949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36949 ⟨trivial, a36948, trivial⟩

theorem a36950 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36950 ⟨trivial, a36949, trivial⟩

theorem a36951 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0923.g36951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36952 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0923.g36952 ⟨a36951, a36950, trivial, trivial⟩

theorem a36953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36953 ⟨trivial, trivial, trivial⟩

theorem a36954 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36954 ⟨trivial, a36953, trivial⟩

theorem a36955 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0923.g36955 ⟨trivial, a36954, trivial, trivial⟩

theorem a36956 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36956 ⟨trivial, a36955, trivial⟩

theorem a36957 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0923.g36957 ⟨trivial, a36956, trivial, trivial⟩

theorem a36958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0923.g36958 ⟨trivial, trivial, trivial⟩

theorem a36959 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0923.g36959 ⟨trivial, a36958, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
