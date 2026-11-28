module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1096
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1097
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1098
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1099
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0273

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a43840 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1096.g43840 ⟨trivial, trivial, a43839, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43841 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1096.g43841 ⟨a43840, a43836, a43831, trivial, trivial, a43823, trivial⟩

theorem a43842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1096.g43842 ⟨a43841, trivial, trivial⟩

theorem a43843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43843 ⟨trivial, a43842, trivial⟩

theorem a43844 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1096.g43844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43845 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1096.g43845 ⟨a43844, trivial, trivial⟩

theorem a43846 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1096.g43846 ⟨trivial, trivial, trivial, trivial⟩

theorem a43847 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43847 ⟨trivial, a43846, trivial⟩

theorem a43848 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1096.g43848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43849 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1096.g43849 ⟨a43848, a43847, trivial⟩

theorem a43850 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43850 ⟨trivial, a43849, trivial⟩

theorem a43851 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1096.g43851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43852 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1096.g43852 ⟨a43851, a43850, trivial, trivial⟩

theorem a43853 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43853 ⟨trivial, a43852, trivial⟩

theorem a43854 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1096.g43854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43855 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43855 ⟨trivial, a43854, trivial⟩

theorem a43856 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1096.g43856 ⟨trivial, a43855, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43857 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1096.g43857 ⟨a43856, a43853, trivial, trivial, trivial, a43845, trivial⟩

theorem a43858 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1096.g43858 ⟨a43857, a43843, a43819, trivial⟩

theorem a43859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1096.g43859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43860 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1096.g43860 ⟨a43859, trivial, trivial⟩

theorem a43861 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43861 ⟨trivial, a43860, trivial⟩

theorem a43862 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1096.g43862 ⟨trivial, trivial, a43861, trivial⟩

theorem a43863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1096.g43863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43864 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1096.g43864 ⟨a43863, trivial, trivial⟩

theorem a43865 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1096.g43865 ⟨trivial, trivial, trivial, trivial⟩

theorem a43866 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1096.g43866 ⟨trivial, trivial, trivial, trivial, trivial, a43865, trivial⟩

theorem a43867 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1096.g43867 ⟨a43866, a43864, trivial⟩

theorem a43868 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1096.g43868 ⟨trivial, trivial, trivial, trivial⟩

theorem a43869 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1096.g43869 ⟨trivial, trivial, trivial⟩

theorem a43870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1096.g43870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43871 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1096.g43871 ⟨a43870, trivial, trivial⟩

theorem a43872 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43872 ⟨trivial, a43871, trivial⟩

theorem a43873 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1096.g43873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43874 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1096.g43874 ⟨a43873, a43872, a43869, trivial⟩

theorem a43875 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1096.g43875 ⟨trivial, a43874, trivial⟩

theorem a43876 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1096.g43876 ⟨trivial, a43875, a43868, trivial⟩

theorem a43877 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1096.g43877 ⟨trivial, trivial, trivial⟩

theorem a43878 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1096.g43878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43879 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1096.g43879 ⟨a43878, a43877, trivial⟩

theorem a43880 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43880 ⟨trivial, a43879, trivial⟩

theorem a43881 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1097.g43881 ⟨trivial, trivial, trivial, trivial⟩

theorem a43882 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1097.g43882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43883 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43883 ⟨trivial, a43882, trivial⟩

theorem a43884 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1097.g43884 ⟨trivial, a43883, trivial, trivial⟩

theorem a43885 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1097.g43885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43886 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 46 Block1097.g43886 ⟨a43885, trivial, a43884, trivial, trivial, trivial, a43881, trivial⟩

theorem a43887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1097.g43887 ⟨a43886, a43880, a43876, trivial, trivial, a43867, trivial⟩

theorem a43888 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1097.g43888 ⟨a43887, trivial, trivial⟩

theorem a43889 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1097.g43889 ⟨trivial, trivial, trivial, trivial⟩

theorem a43890 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43890 ⟨trivial, a43889, trivial⟩

theorem a43891 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43891 ⟨trivial, a43890, trivial⟩

theorem a43892 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1097.g43892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43893 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 23 Block1097.g43893 ⟨a43892, trivial, a43891, trivial, trivial, trivial, trivial⟩

theorem a43894 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1097.g43894 ⟨a43893, trivial, trivial⟩

theorem a43895 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43895 ⟨trivial, a43894, trivial⟩

theorem a43896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1097.g43896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1097.g43897 ⟨a43896, trivial, trivial⟩

theorem a43898 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43898 ⟨trivial, a43897, trivial⟩

theorem a43899 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1097.g43899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43900 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1097.g43900 ⟨a43899, a43898, trivial, trivial⟩

theorem a43901 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1097.g43901 ⟨trivial, trivial, trivial, trivial⟩

theorem a43902 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43902 ⟨trivial, a43901, trivial⟩

theorem a43903 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1097.g43903 ⟨trivial, a43902, trivial, trivial⟩

theorem a43904 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1097.g43904 ⟨trivial, trivial, trivial⟩

theorem a43905 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43905 ⟨trivial, a43904, trivial⟩

theorem a43906 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1097.g43906 ⟨trivial, a43905, trivial, trivial⟩

theorem a43907 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43907 ⟨trivial, a43906, trivial⟩

theorem a43908 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1097.g43908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43909 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1097.g43909 ⟨a43908, a43907, a43903, trivial, trivial, a43900, trivial⟩

theorem a43910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1097.g43910 ⟨a43909, a43895, a43888, trivial⟩

theorem a43911 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1097.g43911 ⟨trivial, trivial, trivial, trivial⟩

theorem a43912 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1097.g43912 ⟨trivial, a43911, trivial⟩

theorem a43913 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1097.g43913 ⟨a43912, a43910, trivial⟩

theorem a43914 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1097.g43914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 119 Block1097.g43915 ⟨trivial, trivial, trivial, a43914, trivial, trivial, trivial, trivial⟩

theorem a43916 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1097.g43916 ⟨a43915, trivial, trivial⟩

theorem a43917 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1097.g43917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43918 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1097.g43918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43919 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1097.g43919 ⟨a43918, trivial, trivial⟩

theorem a43920 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43920 ⟨trivial, a43919, trivial⟩

theorem a43921 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1098.g43921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43922 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1098.g43922 ⟨a43921, a43920, a43917, a43916, trivial⟩

theorem a43923 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1098.g43923 ⟨trivial, trivial, trivial, trivial⟩

theorem a43924 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1098.g43924 ⟨trivial, trivial, a43923, trivial⟩

theorem a43925 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1098.g43925 ⟨trivial, trivial, a43924, trivial⟩

theorem a43926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1098.g43926 ⟨trivial, trivial, trivial, trivial⟩

theorem a43927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43927 ⟨trivial, a43926, trivial⟩

theorem a43928 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1098.g43928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1098.g43929 ⟨a43928, a43927, trivial⟩

theorem a43930 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43930 ⟨trivial, a43929, trivial⟩

theorem a43931 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1098.g43931 ⟨trivial, trivial, trivial, trivial⟩

theorem a43932 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43932 ⟨trivial, a43931, trivial⟩

theorem a43933 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1098.g43933 ⟨trivial, a43932, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43934 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1098.g43934 ⟨a43933, a43930, trivial, trivial⟩

theorem a43935 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1098.g43935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43936 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1098.g43936 ⟨a43935, trivial, trivial⟩

theorem a43937 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43937 ⟨trivial, a43936, trivial⟩

theorem a43938 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1098.g43938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43939 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1098.g43939 ⟨a43938, a43937, trivial, trivial⟩

theorem a43940 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43940 ⟨trivial, a43939, trivial⟩

theorem a43941 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1098.g43941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43942 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1098.g43942 ⟨a43941, a43940, trivial, a43934, trivial⟩

theorem a43943 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43943 ⟨trivial, a43942, trivial⟩

theorem a43944 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1098.g43944 ⟨trivial, trivial, trivial, trivial⟩

theorem a43945 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1098.g43945 ⟨trivial, trivial, trivial, trivial, a43944, trivial⟩

theorem a43946 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1098.g43946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43947 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1098.g43947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43948 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43948 ⟨trivial, a43947, trivial⟩

theorem a43949 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1098.g43949 ⟨trivial, a43948, trivial, trivial, a43946, trivial⟩

theorem a43950 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43950 ⟨trivial, a43949, trivial⟩

theorem a43951 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block1098.g43951 ⟨trivial, a43950, trivial, trivial, trivial, trivial, trivial, trivial, a43945, trivial⟩

theorem a43952 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1098.g43952 ⟨a43951, a43943, a43925, trivial, trivial, trivial, a43922, trivial⟩

theorem a43953 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1098.g43953 ⟨a43952, a43913, a43862, a43858, trivial⟩

theorem a43954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1098.g43954 ⟨trivial, trivial, trivial, trivial⟩

theorem a43955 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1098.g43955 ⟨trivial, trivial, trivial, trivial⟩

theorem a43956 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43956 ⟨trivial, a43955, trivial⟩

theorem a43957 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1098.g43957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43958 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1098.g43958 ⟨a43957, a43956, trivial, a43954, trivial⟩

theorem a43959 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1098.g43959 ⟨trivial, a43958, trivial⟩

theorem a43960 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1099.g43960 ⟨a43959, a43953, trivial⟩

theorem a43961 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1099.g43961 ⟨trivial, trivial, trivial⟩

theorem a43962 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43962 ⟨trivial, a43961, trivial⟩

theorem a43963 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1099.g43963 ⟨trivial, a43962, trivial, trivial, trivial, trivial⟩

theorem a43964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1099.g43964 ⟨a43963, trivial, trivial, trivial⟩

theorem a43965 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1099.g43965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1099.g43966 ⟨a43965, trivial, trivial, trivial⟩

theorem a43967 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43967 ⟨trivial, a43966, trivial⟩

theorem a43968 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43968 ⟨trivial, a43967, trivial⟩

theorem a43969 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43969 ⟨trivial, a43968, trivial⟩

theorem a43970 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1099.g43970 ⟨trivial, a43969, trivial, trivial⟩

theorem a43971 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1099.g43971 ⟨trivial, trivial, trivial, trivial⟩

theorem a43972 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1099.g43972 ⟨trivial, trivial, a43971, trivial, trivial, trivial, trivial, trivial⟩

theorem a43973 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1099.g43973 ⟨a43972, a43970, trivial, trivial⟩

theorem a43974 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43974 ⟨trivial, a43973, trivial⟩

theorem a43975 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1099.g43975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43976 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43976 ⟨trivial, a43975, trivial⟩

theorem a43977 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1099.g43977 ⟨trivial, a43976, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43978 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1099.g43978 ⟨a43977, a43974, trivial, trivial, a43964, trivial⟩

theorem a43979 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1099.g43979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43980 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1099.g43980 ⟨trivial, trivial, a43979, trivial⟩

theorem a43981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1099.g43981 ⟨trivial, trivial, trivial⟩

theorem a43982 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43982 ⟨trivial, a43981, trivial⟩

theorem a43983 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43983 ⟨trivial, a43982, trivial⟩

theorem a43984 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1099.g43984 ⟨trivial, a43983, trivial, trivial⟩

theorem a43985 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1099.g43985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43986 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1099.g43986 ⟨a43985, a43984, trivial, trivial⟩

theorem a43987 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1099.g43987 ⟨trivial, trivial, trivial⟩

theorem a43988 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1099.g43988 ⟨trivial, a43987, trivial, trivial⟩

theorem a43989 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43989 ⟨trivial, a43988, trivial⟩

theorem a43990 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1099.g43990 ⟨trivial, a43989, trivial, trivial⟩

theorem a43991 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1099.g43991 ⟨trivial, trivial, trivial⟩

theorem a43992 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43992 ⟨trivial, a43991, trivial⟩

theorem a43993 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43993 ⟨trivial, a43992, trivial⟩

theorem a43994 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1099.g43994 ⟨trivial, a43993, trivial, trivial⟩

theorem a43995 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1099.g43995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43996 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1099.g43996 ⟨a43995, a43994, trivial, trivial⟩

theorem a43997 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1099.g43997 ⟨trivial, a43996, trivial⟩

theorem a43998 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1099.g43998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43999 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1099.g43999 ⟨a43998, a43997, a43990, trivial, a43986, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
