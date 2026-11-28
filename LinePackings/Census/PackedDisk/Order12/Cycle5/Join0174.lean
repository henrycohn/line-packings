module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0696
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0697
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0698
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0699
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0172
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0173

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a27840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0696.g27840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27841 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27841 ⟨trivial, a27840, trivial⟩

theorem a27842 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0696.g27842 ⟨trivial, trivial, a27841, trivial, trivial⟩

theorem a27843 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27843 ⟨trivial, a27842, trivial⟩

theorem a27844 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0696.g27844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27845 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0696.g27845 ⟨a27844, a27843, trivial, a27839, trivial, trivial⟩

theorem a27846 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0696.g27846 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27847 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27847 ⟨trivial, a27846, trivial⟩

theorem a27848 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0696.g27848 ⟨trivial, a27847, trivial, trivial⟩

theorem a27849 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27849 ⟨trivial, a27848, trivial⟩

theorem a27850 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0696.g27850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27851 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27851 ⟨trivial, a27850, trivial⟩

theorem a27852 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0696.g27852 ⟨trivial, a27851, trivial, trivial⟩

theorem a27853 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0696.g27853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0696.g27854 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27855 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27855 ⟨trivial, a27854, trivial⟩

theorem a27856 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0696.g27856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27857 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0696.g27857 ⟨a27856, trivial, a27855, trivial, trivial⟩

theorem a27858 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27858 ⟨trivial, a27857, trivial⟩

theorem a27859 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0696.g27859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27860 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0696.g27860 ⟨a27859, a27858, trivial, a27853, trivial, trivial⟩

theorem a27861 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27861 ⟨trivial, a27860, trivial⟩

theorem a27862 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0696.g27862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27863 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 158 Block0696.g27863 ⟨a27862, a27861, trivial, a27852, a27849, trivial, trivial, trivial, trivial, a27845, trivial⟩

theorem a27864 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0696.g27864 ⟨a27863, a27837, trivial, a27794, a27780, trivial, trivial, a27772, trivial⟩

theorem a27865 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0696.g27865 ⟨a27864, a27744, a27585, trivial, trivial⟩

theorem a27866 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0696.g27866 ⟨trivial, trivial, trivial, trivial⟩

theorem a27867 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27867 ⟨trivial, a27866, trivial⟩

theorem a27868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0696.g27868 ⟨a27867, trivial⟩

theorem a27869 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0696.g27869 ⟨trivial, trivial, trivial, trivial⟩

theorem a27870 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27870 ⟨trivial, a27869, trivial⟩

theorem a27871 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0696.g27871 ⟨trivial, a27870, trivial, trivial⟩

theorem a27872 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0696.g27872 ⟨a27871, a27868, trivial⟩

theorem a27873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0696.g27873 ⟨trivial, trivial, trivial⟩

theorem a27874 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27874 ⟨trivial, a27873, trivial⟩

theorem a27875 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0696.g27875 ⟨trivial, trivial, trivial⟩

theorem a27876 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0696.g27876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27877 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0696.g27877 ⟨a27876, trivial, a27875, trivial⟩

theorem a27878 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0696.g27878 ⟨trivial, trivial, trivial⟩

theorem a27879 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0696.g27879 ⟨trivial, a27878, trivial⟩

theorem a27880 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0697.g27880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27881 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0697.g27881 ⟨trivial, trivial, trivial, trivial, trivial, a27880, trivial⟩

theorem a27882 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0697.g27882 ⟨a27881, a27879, trivial, trivial, trivial, a27877, trivial⟩

theorem a27883 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0697.g27883 ⟨a27882, a27874, trivial, trivial⟩

theorem a27884 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0697.g27884 ⟨trivial, trivial, trivial⟩

theorem a27885 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0697.g27885 ⟨trivial, trivial, trivial⟩

theorem a27886 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0697.g27886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27887 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0697.g27887 ⟨a27886, trivial, a27885, trivial⟩

theorem a27888 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0697.g27888 ⟨trivial, trivial, trivial⟩

theorem a27889 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27889 ⟨trivial, a27888, trivial⟩

theorem a27890 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0697.g27890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27891 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0697.g27891 ⟨trivial, trivial, trivial, trivial, trivial, a27890, trivial⟩

theorem a27892 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0697.g27892 ⟨a27891, a27889, trivial, trivial, trivial, a27887, trivial⟩

theorem a27893 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0697.g27893 ⟨a27892, a27884, trivial, trivial⟩

theorem a27894 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27894 ⟨trivial, a27893, trivial⟩

theorem a27895 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0697.g27895 ⟨trivial, trivial, trivial, trivial⟩

theorem a27896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0697.g27896 ⟨a27895, a27894, a27883, trivial⟩

theorem a27897 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0697.g27897 ⟨trivial, trivial, trivial, trivial⟩

theorem a27898 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0697.g27898 ⟨trivial, trivial, trivial, trivial⟩

theorem a27899 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0697.g27899 ⟨trivial, trivial, a27898, a27897, trivial⟩

theorem a27900 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0697.g27900 ⟨a27899, a27896, trivial⟩

theorem a27901 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0697.g27901 ⟨trivial, trivial, trivial, trivial⟩

theorem a27902 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27902 ⟨trivial, a27901, trivial⟩

theorem a27903 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0697.g27903 ⟨a27902, trivial⟩

theorem a27904 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0697.g27904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27905 ⟨trivial, a27904, trivial⟩

theorem a27906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27906 ⟨trivial, a27905, trivial⟩

theorem a27907 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27907 ⟨trivial, a27906, trivial⟩

theorem a27908 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0697.g27908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0697.g27909 ⟨a27908, trivial, trivial, a27907, trivial⟩

theorem a27910 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0697.g27910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27911 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0697.g27911 ⟨a27910, a27909, trivial⟩

theorem a27912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0697.g27912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27913 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0697.g27913 ⟨trivial, trivial, trivial, a27912, trivial⟩

theorem a27914 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27914 ⟨trivial, a27913, trivial⟩

theorem a27915 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0697.g27915 ⟨trivial, trivial, a27914, trivial⟩

theorem a27916 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0697.g27916 ⟨trivial, trivial, trivial⟩

theorem a27917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0697.g27917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27918 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0697.g27918 ⟨trivial, a27917, trivial⟩

theorem a27919 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0697.g27919 ⟨trivial, trivial, a27918, trivial⟩

theorem a27920 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27920 ⟨trivial, a27919, trivial⟩

theorem a27921 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0698.g27921 ⟨trivial, trivial, trivial, trivial⟩

theorem a27922 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0698.g27922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27921, trivial⟩

theorem a27923 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 118 Block0698.g27923 ⟨a27922, a27920, trivial, trivial, trivial, a27916, trivial, trivial, a27915, trivial⟩

theorem a27924 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0698.g27924 ⟨a27923, trivial, a27911, trivial, trivial⟩

theorem a27925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0698.g27925 ⟨trivial, trivial, trivial⟩

theorem a27926 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27926 ⟨trivial, a27925, trivial⟩

theorem a27927 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0698.g27927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27928 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0698.g27928 ⟨a27927, a27926, trivial, trivial, trivial⟩

theorem a27929 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0698.g27929 ⟨trivial, trivial, trivial⟩

theorem a27930 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27930 ⟨trivial, a27929, trivial⟩

theorem a27931 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0698.g27931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0698.g27932 ⟨a27931, a27930, trivial, trivial, trivial⟩

theorem a27933 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27933 ⟨trivial, a27932, trivial⟩

theorem a27934 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0698.g27934 ⟨trivial, a27933, a27928, trivial⟩

theorem a27935 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0698.g27935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27936 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0698.g27936 ⟨a27935, a27934, trivial⟩

theorem a27937 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0698.g27937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27938 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0698.g27938 ⟨a27937, trivial, trivial, trivial⟩

theorem a27939 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0698.g27939 ⟨trivial, trivial, trivial, trivial⟩

theorem a27940 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0698.g27940 ⟨trivial, trivial, trivial, trivial⟩

theorem a27941 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0698.g27941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a27940, trivial⟩

theorem a27942 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0698.g27942 ⟨a27941, a27939, trivial, trivial⟩

theorem a27943 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27943 ⟨trivial, a27942, trivial⟩

theorem a27944 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0698.g27944 ⟨trivial, a27943, a27938, trivial⟩

theorem a27945 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0698.g27945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27946 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27946 ⟨trivial, a27945, trivial⟩

theorem a27947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0698.g27947 ⟨trivial, trivial, trivial, trivial⟩

theorem a27948 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27948 ⟨trivial, a27947, trivial⟩

theorem a27949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27949 ⟨trivial, a27948, trivial⟩

theorem a27950 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27950 ⟨trivial, a27949, trivial⟩

theorem a27951 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0698.g27951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0698.g27952 ⟨trivial, trivial, trivial, a27951, trivial⟩

theorem a27953 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27953 ⟨trivial, a27952, trivial⟩

theorem a27954 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0698.g27954 ⟨trivial, trivial, a27953, trivial⟩

theorem a27955 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0698.g27955 ⟨trivial, trivial, trivial, trivial⟩

theorem a27956 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0698.g27956 ⟨trivial, a27955, trivial⟩

theorem a27957 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0698.g27957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27958 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0698.g27958 ⟨a27957, a27956, trivial, trivial, trivial, trivial, trivial, a27954, trivial⟩

theorem a27959 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0698.g27959 ⟨a27958, a27950, a27946, trivial, trivial⟩

theorem a27960 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27960 ⟨trivial, a27959, trivial⟩

theorem a27961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0699.g27961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27962 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0699.g27962 ⟨trivial, trivial, a27961, trivial⟩

theorem a27963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0699.g27963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27964 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27964 ⟨trivial, a27963, trivial⟩

theorem a27965 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0699.g27965 ⟨trivial, trivial, a27964, trivial⟩

theorem a27966 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27966 ⟨trivial, a27965, trivial⟩

theorem a27967 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0699.g27967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27968 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0699.g27968 ⟨a27967, a27966, trivial, a27962, trivial, trivial⟩

theorem a27969 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0699.g27969 ⟨trivial, trivial, trivial, trivial⟩

theorem a27970 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27970 ⟨trivial, a27969, trivial⟩

theorem a27971 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0699.g27971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27972 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27972 ⟨trivial, a27971, trivial⟩

theorem a27973 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0699.g27973 ⟨trivial, a27972, trivial, trivial⟩

theorem a27974 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0699.g27974 ⟨trivial, trivial, trivial, trivial⟩

theorem a27975 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27975 ⟨trivial, a27974, trivial⟩

theorem a27976 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0699.g27976 ⟨trivial, a27975, trivial, trivial, trivial, trivial⟩

theorem a27977 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27977 ⟨trivial, a27976, trivial⟩

theorem a27978 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0699.g27978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27979 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0699.g27979 ⟨a27978, a27977, a27973, a27970, trivial, trivial, trivial, trivial, a27968, trivial⟩

theorem a27980 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0699.g27980 ⟨a27979, a27960, a27944, a27936, trivial, trivial, trivial, a27924, trivial⟩

theorem a27981 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0699.g27981 ⟨a27980, a27903, a27900, trivial, trivial⟩

theorem a27982 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0699.g27982 ⟨trivial, trivial, trivial⟩

theorem a27983 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0699.g27983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27984 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0699.g27984 ⟨a27983, trivial, a27982, trivial, trivial⟩

theorem a27985 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27985 ⟨trivial, a27984, trivial⟩

theorem a27986 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0699.g27986 ⟨a27985, a27981, trivial⟩

theorem a27987 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0699.g27987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0699.g27988 ⟨trivial, trivial, a27987, trivial, trivial⟩

theorem a27989 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27989 ⟨trivial, a27988, trivial⟩

theorem a27990 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0699.g27990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27991 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0699.g27991 ⟨a27990, trivial, trivial, trivial⟩

theorem a27992 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0699.g27992 ⟨trivial, trivial, trivial, trivial⟩

theorem a27993 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27993 ⟨trivial, a27992, trivial⟩

theorem a27994 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0699.g27994 ⟨trivial, a27993, trivial, a27991, trivial⟩

theorem a27995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0699.g27995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27996 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0699.g27996 ⟨trivial, a27995, trivial⟩

theorem a27997 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0699.g27997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27998 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0699.g27998 ⟨a27997, trivial, a27996, trivial, trivial⟩

theorem a27999 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 3, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0699.g27999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
