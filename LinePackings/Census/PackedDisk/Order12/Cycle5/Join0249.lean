module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0996
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0997
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0998
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0999
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0247
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0248

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a39840 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0996.g39840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39841 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0996.g39841 ⟨a39840, trivial, trivial⟩

theorem a39842 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39842 ⟨trivial, a39841, trivial⟩

theorem a39843 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0996.g39843 ⟨trivial, trivial, trivial, trivial⟩

theorem a39844 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0996.g39844 ⟨trivial, trivial, trivial, trivial⟩

theorem a39845 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 118 Block0996.g39845 ⟨trivial, trivial, trivial, a39844, trivial, trivial, a39843, trivial⟩

theorem a39846 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0996.g39846 ⟨a39845, a39842, a39839, trivial⟩

theorem a39847 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39847 ⟨trivial, a39846, trivial⟩

theorem a39848 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0996.g39848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39849 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0996.g39849 ⟨trivial, trivial, trivial, trivial⟩

theorem a39850 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0996.g39850 ⟨trivial, trivial, trivial, trivial⟩

theorem a39851 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39851 ⟨trivial, a39850, trivial⟩

theorem a39852 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0996.g39852 ⟨trivial, a39851, trivial, a39849, trivial⟩

theorem a39853 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39853 ⟨trivial, a39852, trivial⟩

theorem a39854 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0996.g39854 ⟨trivial, a39853, trivial, trivial, trivial, trivial, a39848, trivial⟩

theorem a39855 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0996.g39855 ⟨a39854, a39847, a39834, a39833, trivial⟩

theorem a39856 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39856 ⟨trivial, a39855, trivial⟩

theorem a39857 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0996.g39857 ⟨trivial, trivial, trivial, trivial⟩

theorem a39858 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39858 ⟨trivial, a39857, trivial⟩

theorem a39859 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0996.g39859 ⟨trivial, a39858, trivial, trivial, trivial, trivial⟩

theorem a39860 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0996.g39860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39861 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0996.g39861 ⟨trivial, trivial, trivial, trivial⟩

theorem a39862 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0996.g39862 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39863 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0996.g39863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39864 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39864 ⟨trivial, a39863, trivial⟩

theorem a39865 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0996.g39865 ⟨trivial, a39864, trivial, trivial, a39862, trivial⟩

theorem a39866 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39866 ⟨trivial, a39865, trivial⟩

theorem a39867 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0996.g39867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39868 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block0996.g39868 ⟨a39867, a39866, a39861, a39860, trivial, trivial, trivial, trivial, a39859, trivial⟩

theorem a39869 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0996.g39869 ⟨a39868, a39856, a39824, a39818, trivial, trivial, a39817, trivial⟩

theorem a39870 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0996.g39870 ⟨a39869, a39790, a39644, a39631, trivial⟩

theorem a39871 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0996.g39871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39872 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0996.g39872 ⟨a39871, trivial, trivial⟩

theorem a39873 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0996.g39873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0996.g39874 ⟨a39873, a39872, trivial⟩

theorem a39875 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0996.g39875 ⟨trivial, a39874, trivial⟩

theorem a39876 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0996.g39876 ⟨trivial, a39875, trivial, trivial⟩

theorem a39877 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0996.g39877 ⟨trivial, trivial, trivial⟩

theorem a39878 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0996.g39878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39879 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0996.g39879 ⟨a39878, trivial, a39877, trivial⟩

theorem a39880 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39880 ⟨trivial, a39879, trivial⟩

theorem a39881 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0997.g39881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39882 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0997.g39882 ⟨a39881, a39880, trivial, a39876, trivial⟩

theorem a39883 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0997.g39883 ⟨a39882, trivial⟩

theorem a39884 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0997.g39884 ⟨a39883, a39870, trivial⟩

theorem a39885 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0997.g39885 ⟨trivial, trivial, trivial, trivial⟩

theorem a39886 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0997.g39886 ⟨a39885, trivial⟩

theorem a39887 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39887 ⟨trivial, a39886, trivial⟩

theorem a39888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0997.g39888 ⟨trivial, trivial, trivial⟩

theorem a39889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0997.g39889 ⟨trivial, trivial, a39888, trivial⟩

theorem a39890 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0997.g39890 ⟨trivial, trivial, trivial, trivial⟩

theorem a39891 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0997.g39891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39892 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39892 ⟨trivial, a39891, trivial⟩

theorem a39893 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39893 ⟨trivial, a39892, trivial⟩

theorem a39894 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0997.g39894 ⟨trivial, a39893, trivial, trivial⟩

theorem a39895 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0997.g39895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0997.g39896 ⟨a39895, a39894, a39890, trivial, trivial, trivial, trivial⟩

theorem a39897 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0997.g39897 ⟨a39896, trivial, trivial⟩

theorem a39898 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0997.g39898 ⟨trivial, trivial, trivial, trivial⟩

theorem a39899 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block0997.g39899 ⟨trivial, trivial, a39898, trivial, trivial, trivial, trivial⟩

theorem a39900 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0997.g39900 ⟨a39899, a39897, trivial⟩

theorem a39901 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39901 ⟨trivial, a39900, trivial⟩

theorem a39902 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0997.g39902 ⟨trivial, trivial, trivial, trivial⟩

theorem a39903 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39903 ⟨trivial, a39902, trivial⟩

theorem a39904 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0997.g39904 ⟨trivial, a39903, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39905 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0997.g39905 ⟨a39904, a39901, a39889, a39887, trivial⟩

theorem a39906 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0997.g39906 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0997.g39907 ⟨trivial, trivial, trivial, trivial⟩

theorem a39908 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0997.g39908 ⟨trivial, trivial, a39907, trivial⟩

theorem a39909 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0997.g39909 ⟨trivial, trivial, trivial⟩

theorem a39910 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0997.g39910 ⟨trivial, a39909, trivial, trivial⟩

theorem a39911 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0997.g39911 ⟨trivial, a39910, trivial, trivial, trivial⟩

theorem a39912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0997.g39912 ⟨a39911, trivial, trivial⟩

theorem a39913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0997.g39913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39914 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0997.g39914 ⟨a39913, a39912, trivial⟩

theorem a39915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0997.g39915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39916 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0997.g39916 ⟨a39915, trivial, trivial⟩

theorem a39917 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0997.g39917 ⟨trivial, a39916, trivial⟩

theorem a39918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0997.g39918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39919 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0997.g39919 ⟨a39918, trivial, trivial⟩

theorem a39920 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39920 ⟨trivial, a39919, trivial⟩

theorem a39921 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39921 ⟨trivial, a39920, trivial⟩

theorem a39922 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0998.g39922 ⟨trivial, a39921, a39917, trivial⟩

theorem a39923 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39923 ⟨trivial, trivial, trivial, trivial⟩

theorem a39924 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39924 ⟨trivial, trivial, trivial, trivial⟩

theorem a39925 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block0998.g39925 ⟨trivial, a39924, a39923, trivial, trivial, trivial, trivial⟩

theorem a39926 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0998.g39926 ⟨a39925, trivial, trivial⟩

theorem a39927 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0998.g39927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0998.g39928 ⟨a39927, a39926, trivial⟩

theorem a39929 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39929 ⟨trivial, a39928, trivial⟩

theorem a39930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39930 ⟨trivial, trivial, trivial, trivial⟩

theorem a39931 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0998.g39931 ⟨trivial, trivial, a39930, trivial⟩

theorem a39932 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39932 ⟨trivial, a39931, trivial⟩

theorem a39933 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0998.g39933 ⟨trivial, a39932, trivial, trivial⟩

theorem a39934 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0998.g39934 ⟨trivial, trivial, a39933, trivial, trivial, trivial, trivial, trivial⟩

theorem a39935 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0998.g39935 ⟨a39934, a39929, a39922, a39914, trivial⟩

theorem a39936 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39936 ⟨trivial, a39935, trivial⟩

theorem a39937 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0998.g39937 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39938 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39938 ⟨trivial, trivial, trivial, trivial⟩

theorem a39939 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39939 ⟨trivial, a39938, trivial⟩

theorem a39940 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0998.g39940 ⟨trivial, a39939, trivial, trivial, trivial, trivial⟩

theorem a39941 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39941 ⟨trivial, a39940, trivial⟩

theorem a39942 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0998.g39942 ⟨trivial, a39941, trivial, trivial, trivial, trivial, trivial, a39937, trivial⟩

theorem a39943 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0998.g39943 ⟨a39942, a39936, a39908, a39906, a39905, trivial⟩

theorem a39944 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0998.g39944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0998.g39945 ⟨a39944, trivial, trivial⟩

theorem a39946 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39946 ⟨trivial, trivial, trivial, trivial⟩

theorem a39947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0998.g39947 ⟨a39946, trivial, trivial⟩

theorem a39948 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39948 ⟨trivial, trivial, trivial, trivial⟩

theorem a39949 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0998.g39949 ⟨trivial, a39948, trivial, trivial⟩

theorem a39950 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39950 ⟨trivial, a39949, trivial⟩

theorem a39951 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0998.g39951 ⟨trivial, a39950, trivial, trivial, trivial, trivial⟩

theorem a39952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0998.g39952 ⟨a39951, a39947, a39945, trivial⟩

theorem a39953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0998.g39953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0998.g39954 ⟨a39953, trivial, trivial⟩

theorem a39955 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0998.g39955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39956 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0998.g39956 ⟨a39955, a39954, trivial⟩

theorem a39957 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0998.g39957 ⟨trivial, trivial, trivial, trivial⟩

theorem a39958 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0998.g39958 ⟨trivial, a39957, trivial⟩

theorem a39959 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0998.g39959 ⟨a39958, trivial⟩

theorem a39960 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0999.g39960 ⟨trivial, trivial, trivial, trivial⟩

theorem a39961 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0999.g39961 ⟨trivial, trivial, trivial, trivial⟩

theorem a39962 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39962 ⟨trivial, a39961, trivial⟩

theorem a39963 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0999.g39963 ⟨trivial, a39962, a39960, trivial⟩

theorem a39964 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0999.g39964 ⟨a39963, a39959, a39956, trivial⟩

theorem a39965 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0999.g39965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39966 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0999.g39966 ⟨a39965, trivial, trivial, trivial⟩

theorem a39967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0999.g39967 ⟨trivial, trivial, a39966, trivial⟩

theorem a39968 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0999.g39968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0999.g39969 ⟨a39968, a39967, trivial⟩

theorem a39970 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0999.g39970 ⟨trivial, trivial, trivial, trivial⟩

theorem a39971 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0999.g39971 ⟨trivial, trivial, trivial, trivial⟩

theorem a39972 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0999.g39972 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39973 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0999.g39973 ⟨trivial, trivial, a39972, trivial⟩

theorem a39974 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0999.g39974 ⟨trivial, trivial, a39973, trivial⟩

theorem a39975 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0999.g39975 ⟨trivial, trivial, trivial, trivial⟩

theorem a39976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0999.g39976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39977 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0999.g39977 ⟨trivial, trivial, a39976, trivial⟩

theorem a39978 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39978 ⟨trivial, a39977, trivial⟩

theorem a39979 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0999.g39979 ⟨trivial, a39978, a39975, trivial⟩

theorem a39980 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0999.g39980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39981 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0999.g39981 ⟨a39980, a39979, a39974, a39971, trivial, trivial, a39970, trivial⟩

theorem a39982 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0999.g39982 ⟨a39981, a39969, trivial, trivial⟩

theorem a39983 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0999.g39983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39984 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0999.g39984 ⟨a39983, trivial, trivial, trivial⟩

theorem a39985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39985 ⟨trivial, a39984, trivial⟩

theorem a39986 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39986 ⟨trivial, a39985, trivial⟩

theorem a39987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0999.g39987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39988 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0999.g39988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39989 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39989 ⟨trivial, a39988, trivial⟩

theorem a39990 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39990 ⟨trivial, a39989, trivial⟩

theorem a39991 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block0999.g39991 ⟨trivial, trivial, a39990, trivial, trivial, trivial, a39987, trivial⟩

theorem a39992 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0999.g39992 ⟨a39991, a39986, trivial, trivial⟩

theorem a39993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0999.g39993 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39994 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0999.g39994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0999.g39995 ⟨a39994, trivial, a39993, trivial⟩

theorem a39996 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39996 ⟨trivial, a39995, trivial⟩

theorem a39997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0999.g39997 ⟨trivial, a39996, trivial⟩

theorem a39998 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0999.g39998 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39999 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0999.g39999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
