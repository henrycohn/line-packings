module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2096
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2097
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2098
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2099
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0519
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0521
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0522
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0523

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a83840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2096.g83840 ⟨trivial, trivial, trivial⟩

theorem a83841 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2096.g83841 ⟨trivial, trivial, trivial⟩

theorem a83842 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2096.g83842 ⟨trivial, a83841, a83840, trivial⟩

theorem a83843 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2096.g83843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2096.g83844 ⟨a83843, a83842, a83839, trivial⟩

theorem a83845 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83845 ⟨trivial, a83844, trivial⟩

theorem a83846 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2096.g83846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83847 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2096.g83847 ⟨a83846, a83845, a83838, trivial, trivial⟩

theorem a83848 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83848 ⟨trivial, a83847, trivial⟩

theorem a83849 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2096.g83849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83850 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2096.g83850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83851 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83851 ⟨trivial, a83850, trivial⟩

theorem a83852 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2096.g83852 ⟨trivial, a83851, trivial, trivial, trivial, a83849, trivial⟩

theorem a83853 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2096.g83853 ⟨a83852, a83848, a83834, trivial⟩

theorem a83854 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83854 ⟨trivial, a83853, trivial⟩

theorem a83855 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2096.g83855 ⟨trivial, trivial, trivial, trivial⟩

theorem a83856 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2096.g83856 ⟨trivial, trivial, a83855, trivial⟩

theorem a83857 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2096.g83857 ⟨a83856, a83854, trivial⟩

theorem a83858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2096.g83858 ⟨trivial, trivial, trivial, trivial⟩

theorem a83859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2096.g83859 ⟨trivial, trivial, trivial, trivial⟩

theorem a83860 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83860 ⟨trivial, a83859, trivial⟩

theorem a83861 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2096.g83861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83862 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2096.g83862 ⟨a83861, a83860, trivial⟩

theorem a83863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2096.g83863 ⟨trivial, trivial, trivial, trivial⟩

theorem a83864 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2096.g83864 ⟨trivial, trivial, trivial, trivial, trivial, a83863, trivial⟩

theorem a83865 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2096.g83865 ⟨a83864, a83862, trivial⟩

theorem a83866 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83866 ⟨trivial, a83865, trivial⟩

theorem a83867 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2096.g83867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83868 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2096.g83868 ⟨a83867, a83866, a83858, trivial, trivial⟩

theorem a83869 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2096.g83869 ⟨trivial, trivial, trivial⟩

theorem a83870 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83870 ⟨trivial, a83869, trivial⟩

theorem a83871 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2096.g83871 ⟨trivial, a83870, trivial, trivial⟩

theorem a83872 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2096.g83872 ⟨trivial, trivial, trivial⟩

theorem a83873 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2096.g83873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83874 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2096.g83874 ⟨a83873, a83872, trivial⟩

theorem a83875 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83875 ⟨trivial, a83874, trivial⟩

theorem a83876 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2096.g83876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83877 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2096.g83877 ⟨a83876, a83875, a83871, trivial, trivial⟩

theorem a83878 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2096.g83878 ⟨trivial, a83877, trivial⟩

theorem a83879 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2096.g83879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83880 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2097.g83880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a83879, trivial⟩

theorem a83881 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2097.g83881 ⟨a83880, a83878, trivial, a83868, trivial⟩

theorem a83882 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83882 ⟨trivial, a83881, trivial⟩

theorem a83883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2097.g83883 ⟨trivial, trivial, trivial⟩

theorem a83884 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83884 ⟨trivial, a83883, trivial⟩

theorem a83885 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2097.g83885 ⟨trivial, trivial, a83884, trivial⟩

theorem a83886 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83886 ⟨trivial, a83885, trivial⟩

theorem a83887 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2097.g83887 ⟨trivial, a83886, trivial, trivial, trivial, trivial⟩

theorem a83888 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2097.g83888 ⟨trivial, trivial, trivial, trivial⟩

theorem a83889 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2097.g83889 ⟨trivial, trivial, trivial, trivial⟩

theorem a83890 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83890 ⟨trivial, a83889, trivial⟩

theorem a83891 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2097.g83891 ⟨trivial, a83890, a83888, trivial, trivial, trivial⟩

theorem a83892 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83892 ⟨trivial, a83891, trivial⟩

theorem a83893 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2097.g83893 ⟨trivial, a83892, trivial, trivial, trivial, a83887, trivial⟩

theorem a83894 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2097.g83894 ⟨trivial, trivial, trivial, trivial⟩

theorem a83895 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2097.g83895 ⟨trivial, a83894, trivial, trivial, trivial⟩

theorem a83896 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83896 ⟨trivial, a83895, trivial⟩

theorem a83897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2097.g83897 ⟨trivial, a83896, trivial, trivial, trivial, trivial⟩

theorem a83898 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2097.g83898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83899 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83899 ⟨trivial, a83898, trivial⟩

theorem a83900 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2097.g83900 ⟨trivial, a83899, trivial, trivial⟩

theorem a83901 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2097.g83901 ⟨trivial, trivial, trivial, trivial⟩

theorem a83902 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2097.g83902 ⟨trivial, a83901, trivial, trivial, trivial⟩

theorem a83903 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83903 ⟨trivial, a83902, trivial⟩

theorem a83904 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2097.g83904 ⟨trivial, a83903, a83900, trivial, trivial, trivial⟩

theorem a83905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83905 ⟨trivial, a83904, trivial⟩

theorem a83906 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2097.g83906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83907 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2097.g83907 ⟨a83906, a83905, trivial, a83897, trivial⟩

theorem a83908 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2097.g83908 ⟨a83907, trivial⟩

theorem a83909 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83909 ⟨trivial, a83908, trivial⟩

theorem a83910 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2097.g83910 ⟨trivial, trivial, trivial, trivial⟩

theorem a83911 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83911 ⟨trivial, a83910, trivial⟩

theorem a83912 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2097.g83912 ⟨trivial, a83911, trivial, trivial, trivial, trivial⟩

theorem a83913 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2097.g83913 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83914 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83914 ⟨trivial, a83913, trivial⟩

theorem a83915 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2097.g83915 ⟨trivial, a83914, trivial, trivial, a83912, trivial⟩

theorem a83916 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2097.g83916 ⟨trivial, a83915, trivial⟩

theorem a83917 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2097.g83917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83918 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2097.g83918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83919 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2097.g83919 ⟨a83918, trivial⟩

theorem a83920 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2098.g83920 ⟨a83919, trivial, trivial, trivial, trivial, trivial, a83917, trivial⟩

theorem a83921 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2098.g83921 ⟨a83920, a83916, a83909, trivial, trivial, trivial, trivial, a83893, trivial⟩

theorem a83922 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2098.g83922 ⟨a83921, a83882, a83857, trivial, trivial, trivial, trivial, a83816, trivial⟩

theorem a83923 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2098.g83923 ⟨a83922, a83781, a83704, trivial, trivial, trivial, a83641, trivial⟩

theorem a83924 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2098.g83924 ⟨a83923, a83502, trivial, trivial, a83398, trivial⟩

theorem a83925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2098.g83925 ⟨a83924, a83188, trivial⟩

theorem a83926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2098.g83926 ⟨trivial, trivial, trivial, trivial⟩

theorem a83927 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2098.g83927 ⟨trivial, trivial, trivial, trivial⟩

theorem a83928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2098.g83928 ⟨trivial, a83927, trivial⟩

theorem a83929 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2098.g83929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83930 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2098.g83930 ⟨a83929, a83928, a83926, trivial⟩

theorem a83931 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2098.g83931 ⟨a83930, trivial⟩

theorem a83932 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2098.g83932 ⟨trivial, a83931, trivial⟩

theorem a83933 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2098.g83933 ⟨trivial, trivial, trivial⟩

theorem a83934 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2098.g83934 ⟨a83933, trivial⟩

theorem a83935 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2098.g83935 ⟨trivial, trivial, trivial, trivial⟩

theorem a83936 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2098.g83936 ⟨a83935, trivial⟩

theorem a83937 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2098.g83937 ⟨trivial, a83936, trivial, trivial, trivial, trivial⟩

theorem a83938 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2098.g83938 ⟨a83937, a83934, a83932, trivial, trivial, trivial⟩

theorem a83939 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2098.g83939 ⟨a83938, trivial, trivial⟩

theorem a83940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2098.g83940 ⟨a83939, trivial, trivial⟩

theorem a83941 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2098.g83941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83942 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2098.g83942 ⟨a83941, trivial, trivial, trivial, trivial, trivial⟩

theorem a83943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2098.g83943 ⟨a83942, trivial, trivial, trivial, trivial⟩

theorem a83944 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2098.g83944 ⟨a83943, a83940, trivial⟩

theorem a83945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2098.g83945 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83946 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2098.g83946 ⟨a83945, trivial, trivial⟩

theorem a83947 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2098.g83947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83948 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2098.g83948 ⟨a83947, trivial, a83946, trivial⟩

theorem a83949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2098.g83949 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83950 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2098.g83950 ⟨a83949, trivial, trivial⟩

theorem a83951 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2098.g83951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83952 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2098.g83952 ⟨a83951, a83950, trivial⟩

theorem a83953 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2098.g83953 ⟨a83952, trivial⟩

theorem a83954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2098.g83954 ⟨trivial, trivial, trivial⟩

theorem a83955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2098.g83955 ⟨trivial, a83954, trivial⟩

theorem a83956 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2098.g83956 ⟨trivial, a83955, trivial, trivial⟩

theorem a83957 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2098.g83957 ⟨trivial, trivial, trivial, a83956, trivial⟩

theorem a83958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2098.g83958 ⟨trivial, trivial, trivial, trivial⟩

theorem a83959 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2098.g83959 ⟨trivial, a83958, trivial⟩

theorem a83960 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83960 ⟨trivial, a83959, trivial⟩

theorem a83961 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83961 ⟨trivial, a83960, trivial⟩

theorem a83962 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2099.g83962 ⟨trivial, trivial, trivial, trivial⟩

theorem a83963 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2099.g83963 ⟨trivial, trivial, a83962, trivial⟩

theorem a83964 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2099.g83964 ⟨a83963, trivial⟩

theorem a83965 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2099.g83965 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83966 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2099.g83966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a83965, trivial⟩

theorem a83967 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2099.g83967 ⟨a83966, a83964, a83961, trivial, trivial, trivial, a83957, trivial⟩

theorem a83968 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2099.g83968 ⟨a83967, a83953, trivial, trivial, a83948, trivial⟩

theorem a83969 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2099.g83969 ⟨a83968, a83944, trivial⟩

theorem a83970 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2099.g83970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83971 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2099.g83971 ⟨a83970, trivial, trivial⟩

theorem a83972 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83972 ⟨trivial, a83971, trivial⟩

theorem a83973 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2099.g83973 ⟨a83972, a83969, trivial⟩

theorem a83974 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2099.g83974 ⟨a83973, a83925, trivial⟩

theorem a83975 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2099.g83975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83976 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2099.g83976 ⟨a83975, trivial, trivial⟩

theorem a83977 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2099.g83977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83978 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2099.g83978 ⟨trivial, trivial, a83977, trivial⟩

theorem a83979 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83979 ⟨trivial, a83978, trivial⟩

theorem a83980 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2099.g83980 ⟨trivial, a83979, trivial, trivial, trivial, trivial⟩

theorem a83981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2099.g83981 ⟨a83980, a83976, trivial, trivial⟩

theorem a83982 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83982 ⟨trivial, a83981, trivial⟩

theorem a83983 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2099.g83983 ⟨trivial, trivial, trivial⟩

theorem a83984 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83984 ⟨trivial, a83983, trivial⟩

theorem a83985 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2099.g83985 ⟨trivial, a83984, trivial, trivial, trivial, trivial⟩

theorem a83986 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2099.g83986 ⟨a83985, a83982, trivial⟩

theorem a83987 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2099.g83987 ⟨trivial, trivial, trivial, trivial⟩

theorem a83988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2099.g83988 ⟨trivial, trivial, trivial, trivial⟩

theorem a83989 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83989 ⟨trivial, a83988, trivial⟩

theorem a83990 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2099.g83990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83991 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2099.g83991 ⟨a83990, a83989, a83987, trivial⟩

theorem a83992 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2099.g83992 ⟨a83991, trivial⟩

theorem a83993 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2099.g83993 ⟨trivial, trivial, trivial, trivial⟩

theorem a83994 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2099.g83994 ⟨trivial, trivial, trivial, trivial⟩

theorem a83995 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2099.g83995 ⟨trivial, a83994, trivial⟩

theorem a83996 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2099.g83996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83997 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2099.g83997 ⟨a83996, a83995, a83993, trivial⟩

theorem a83998 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2099.g83998 ⟨a83997, trivial⟩

theorem a83999 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2099.g83999 ⟨trivial, a83998, trivial, a83992, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
