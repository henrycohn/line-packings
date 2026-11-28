module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0696
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0697
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0698
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0699
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0173

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a27840 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0696.g27840 ⟨a27839, trivial⟩

theorem a27841 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0696.g27841 ⟨trivial, trivial, trivial, trivial⟩

theorem a27842 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0696.g27842 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27843 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0696.g27843 ⟨a27842, a27841, trivial⟩

theorem a27844 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0696.g27844 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27845 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0696.g27845 ⟨a27844, a27843, a27840, trivial⟩

theorem a27846 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0696.g27846 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27847 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0696.g27847 ⟨a27846, a27845, trivial⟩

theorem a27848 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0696.g27848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27849 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0696.g27849 ⟨trivial, trivial, a27848, trivial⟩

theorem a27850 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0696.g27850 ⟨trivial, trivial, trivial⟩

theorem a27851 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27851 ⟨trivial, a27850, trivial⟩

theorem a27852 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27852 ⟨trivial, a27851, trivial⟩

theorem a27853 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0696.g27853 ⟨trivial, trivial, a27852, trivial, trivial⟩

theorem a27854 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0696.g27854 ⟨trivial, trivial, trivial⟩

theorem a27855 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0696.g27855 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27856 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0696.g27856 ⟨a27855, trivial, a27854, trivial⟩

theorem a27857 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27857 ⟨trivial, a27856, trivial⟩

theorem a27858 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27858 ⟨trivial, a27857, trivial⟩

theorem a27859 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27859 ⟨trivial, a27858, trivial⟩

theorem a27860 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0696.g27860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27861 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0696.g27861 ⟨a27860, trivial, trivial, trivial⟩

theorem a27862 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27862 ⟨trivial, a27861, trivial⟩

theorem a27863 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0696.g27863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27864 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0696.g27864 ⟨a27863, trivial, trivial⟩

theorem a27865 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0696.g27865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27866 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0696.g27866 ⟨a27865, a27864, a27862, trivial⟩

theorem a27867 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0696.g27867 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27868 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0696.g27868 ⟨a27867, a27866, trivial⟩

theorem a27869 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27869 ⟨trivial, a27868, trivial⟩

theorem a27870 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0696.g27870 ⟨trivial, trivial, trivial, trivial⟩

theorem a27871 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0696.g27871 ⟨trivial, trivial, a27870, trivial⟩

theorem a27872 : GoodAt (mkPar 11 4) tab11 [4, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0696.g27872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27873 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0696.g27873 ⟨trivial, trivial, trivial, trivial⟩

theorem a27874 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0696.g27874 ⟨trivial, trivial, a27873, trivial⟩

theorem a27875 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27875 ⟨trivial, a27874, trivial⟩

theorem a27876 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27876 ⟨trivial, a27875, trivial⟩

theorem a27877 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0696.g27877 ⟨trivial, trivial, trivial, trivial⟩

theorem a27878 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0696.g27878 ⟨trivial, trivial, a27877, trivial⟩

theorem a27879 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0696.g27879 ⟨trivial, a27878, trivial⟩

theorem a27880 : GoodAt (mkPar 11 4) tab11 [8, 6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0697.g27880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27881 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 46 Block0697.g27881 ⟨a27880, a27879, a27876, trivial, a27872, trivial, trivial, trivial, a27871, trivial⟩

theorem a27882 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0697.g27882 ⟨a27881, a27869, a27859, a27853, a27849, trivial, a27847, trivial⟩

theorem a27883 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0697.g27883 ⟨a27882, trivial, trivial⟩

theorem a27884 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0697.g27884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27885 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0697.g27885 ⟨a27884, trivial, trivial⟩

theorem a27886 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27886 ⟨trivial, a27885, trivial⟩

theorem a27887 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0697.g27887 ⟨a27886, a27883, trivial⟩

theorem a27888 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0697.g27888 ⟨trivial, trivial, trivial, trivial⟩

theorem a27889 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27889 ⟨trivial, a27888, trivial⟩

theorem a27890 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0697.g27890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27891 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0697.g27891 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27892 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0697.g27892 ⟨trivial, trivial, trivial, trivial⟩

theorem a27893 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0697.g27893 ⟨trivial, trivial, a27892, trivial⟩

theorem a27894 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27894 ⟨trivial, a27893, trivial⟩

theorem a27895 : GoodAt (mkPar 11 4) tab11 [7, 1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 10 1023 Block0697.g27895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27896 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 22 Block0697.g27896 ⟨a27895, a27894, a27891, trivial, a27890, trivial, trivial, a27889, trivial⟩

theorem a27897 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0697.g27897 ⟨a27896, trivial, trivial⟩

theorem a27898 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0697.g27898 ⟨trivial, trivial, trivial, trivial⟩

theorem a27899 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0697.g27899 ⟨trivial, trivial, trivial, a27898, trivial⟩

theorem a27900 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0697.g27900 ⟨trivial, trivial, trivial⟩

theorem a27901 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27901 ⟨trivial, a27900, trivial⟩

theorem a27902 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0697.g27902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27903 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0697.g27903 ⟨a27902, a27901, trivial, trivial⟩

theorem a27904 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0697.g27904 ⟨trivial, trivial, a27903, trivial⟩

theorem a27905 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0697.g27905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27906 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0697.g27906 ⟨a27905, trivial, trivial, trivial⟩

theorem a27907 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27907 ⟨trivial, a27906, trivial⟩

theorem a27908 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0697.g27908 ⟨trivial, trivial, trivial, trivial⟩

theorem a27909 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0697.g27909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27910 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0697.g27910 ⟨a27909, a27908, trivial⟩

theorem a27911 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0697.g27911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27912 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0697.g27912 ⟨a27911, a27910, a27907, trivial⟩

theorem a27913 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0697.g27913 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27914 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0697.g27914 ⟨a27913, a27912, trivial⟩

theorem a27915 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27915 ⟨trivial, a27914, trivial⟩

theorem a27916 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0697.g27916 ⟨trivial, trivial, trivial, trivial⟩

theorem a27917 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0697.g27917 ⟨trivial, a27916, trivial⟩

theorem a27918 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0697.g27918 ⟨trivial, trivial, trivial, trivial⟩

theorem a27919 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0697.g27919 ⟨trivial, trivial, a27918, trivial⟩

theorem a27920 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27920 ⟨trivial, a27919, trivial⟩

theorem a27921 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0698.g27921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27922 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0698.g27922 ⟨a27921, a27920, trivial, trivial, trivial, trivial, trivial, a27917, trivial⟩

theorem a27923 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0698.g27923 ⟨a27922, a27915, trivial, trivial⟩

theorem a27924 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27924 ⟨trivial, a27923, trivial⟩

theorem a27925 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0698.g27925 ⟨trivial, trivial, trivial, trivial⟩

theorem a27926 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27926 ⟨trivial, a27925, trivial⟩

theorem a27927 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27927 ⟨trivial, a27926, trivial⟩

theorem a27928 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0698.g27928 ⟨trivial, a27927, trivial, trivial⟩

theorem a27929 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0698.g27929 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27930 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0698.g27930 ⟨trivial, trivial, trivial, trivial⟩

theorem a27931 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0698.g27931 ⟨trivial, trivial, trivial, trivial⟩

theorem a27932 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27932 ⟨trivial, a27931, trivial⟩

theorem a27933 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27933 ⟨trivial, a27932, trivial⟩

theorem a27934 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0698.g27934 ⟨trivial, a27933, trivial, trivial, trivial⟩

theorem a27935 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27935 ⟨trivial, a27934, trivial⟩

theorem a27936 : GoodAt (mkPar 11 4) tab11 [8, 5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0698.g27936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27937 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 46 Block0698.g27937 ⟨a27936, a27935, a27930, trivial, a27929, trivial, trivial, trivial, a27928, trivial⟩

theorem a27938 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0698.g27938 ⟨a27937, a27924, a27904, a27899, trivial, a27897, trivial⟩

theorem a27939 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0698.g27939 ⟨a27938, a27887, a27837, trivial⟩

theorem a27940 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0698.g27940 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27941 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0698.g27941 ⟨a27940, trivial, trivial, trivial⟩

theorem a27942 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0698.g27942 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27943 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0698.g27943 ⟨a27942, trivial, a27941, trivial⟩

theorem a27944 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27944 ⟨trivial, a27943, trivial⟩

theorem a27945 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0698.g27945 ⟨a27944, trivial⟩

theorem a27946 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0698.g27946 ⟨trivial, trivial, trivial, trivial⟩

theorem a27947 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0698.g27947 ⟨trivial, trivial, trivial, trivial⟩

theorem a27948 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0698.g27948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27949 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0698.g27949 ⟨a27948, trivial, a27947, trivial⟩

theorem a27950 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0698.g27950 ⟨trivial, a27949, trivial⟩

theorem a27951 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0698.g27951 ⟨trivial, a27950, a27946, trivial⟩

theorem a27952 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0698.g27952 ⟨a27951, a27945, trivial⟩

theorem a27953 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0698.g27953 ⟨trivial, trivial, trivial⟩

theorem a27954 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0698.g27954 ⟨a27953, trivial⟩

theorem a27955 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0698.g27955 ⟨trivial, trivial, trivial⟩

theorem a27956 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0698.g27956 ⟨trivial, a27955, trivial, trivial⟩

theorem a27957 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0698.g27957 ⟨a27956, a27954, trivial⟩

theorem a27958 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0698.g27958 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27959 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0698.g27959 ⟨trivial, trivial, trivial, a27958, trivial⟩

theorem a27960 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0699.g27960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27961 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0699.g27961 ⟨trivial, trivial, trivial⟩

theorem a27962 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0699.g27962 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27963 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0699.g27963 ⟨a27962, a27961, trivial⟩

theorem a27964 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0699.g27964 ⟨trivial, trivial, trivial, trivial⟩

theorem a27965 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0699.g27965 ⟨a27964, trivial, a27963, trivial⟩

theorem a27966 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27967 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0699.g27967 ⟨a27966, trivial, trivial, trivial, trivial, trivial⟩

theorem a27968 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27969 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0699.g27969 ⟨a27968, trivial, a27967, trivial⟩

theorem a27970 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27971 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0699.g27971 ⟨a27970, trivial, trivial, trivial, trivial⟩

theorem a27972 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0699.g27972 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27973 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0699.g27973 ⟨trivial, a27972, trivial⟩

theorem a27974 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0699.g27974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27975 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0699.g27975 ⟨a27974, a27973, trivial, trivial, trivial, trivial, trivial⟩

theorem a27976 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0699.g27976 ⟨a27975, a27971, a27969, trivial⟩

theorem a27977 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0699.g27977 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27978 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27979 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0699.g27979 ⟨a27978, trivial, a27977, trivial⟩

theorem a27980 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27981 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0699.g27981 ⟨a27980, trivial, a27979, trivial⟩

theorem a27982 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0699.g27982 ⟨trivial, a27981, trivial⟩

theorem a27983 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27984 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0699.g27984 ⟨trivial, trivial, a27983, trivial⟩

theorem a27985 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0699.g27985 ⟨trivial, trivial, a27984, trivial⟩

theorem a27986 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0699.g27986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27987 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0699.g27987 ⟨trivial, a27986, trivial⟩

theorem a27988 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0699.g27988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27989 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0699.g27989 ⟨a27988, a27987, trivial, trivial, trivial, trivial, a27985, trivial⟩

theorem a27990 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0699.g27990 ⟨a27989, a27982, a27976, trivial⟩

theorem a27991 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0699.g27991 ⟨trivial, trivial, trivial, trivial⟩

theorem a27992 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0699.g27992 ⟨trivial, a27991, trivial⟩

theorem a27993 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0699.g27993 ⟨a27992, a27990, trivial⟩

theorem a27994 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0699.g27994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27995 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0699.g27995 ⟨trivial, trivial, a27994, trivial⟩

theorem a27996 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0699.g27996 ⟨trivial, trivial, a27995, trivial⟩

theorem a27997 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0699.g27997 ⟨trivial, trivial, trivial, trivial⟩

theorem a27998 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0699.g27998 ⟨trivial, a27997, trivial⟩

theorem a27999 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0699.g27999 ⟨trivial, a27998, a27996, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
