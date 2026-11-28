module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1996
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1997
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1998
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1999
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0498

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a79840 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79840 ⟨trivial, a79839, trivial⟩

theorem a79841 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1996.g79841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1996.g79842 ⟨a79841, trivial, trivial, trivial⟩

theorem a79843 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1996.g79843 ⟨trivial, trivial, trivial⟩

theorem a79844 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79844 ⟨trivial, a79843, trivial⟩

theorem a79845 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1996.g79845 ⟨trivial, trivial, trivial, trivial⟩

theorem a79846 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79846 ⟨trivial, a79845, trivial⟩

theorem a79847 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1996.g79847 ⟨trivial, a79846, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79848 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1996.g79848 ⟨a79847, a79844, trivial, trivial⟩

theorem a79849 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79849 ⟨trivial, a79848, trivial⟩

theorem a79850 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1996.g79850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79851 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1996.g79851 ⟨a79850, a79849, trivial, trivial, trivial, trivial, a79842, trivial⟩

theorem a79852 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1996.g79852 ⟨a79851, a79840, trivial, trivial⟩

theorem a79853 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1996.g79853 ⟨trivial, trivial, trivial⟩

theorem a79854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1996.g79854 ⟨trivial, trivial, trivial⟩

theorem a79855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1996.g79855 ⟨trivial, trivial, trivial, trivial, trivial, a79854, trivial⟩

theorem a79856 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1996.g79856 ⟨a79855, trivial, trivial⟩

theorem a79857 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1996.g79857 ⟨trivial, trivial, a79856, trivial⟩

theorem a79858 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1996.g79858 ⟨trivial, trivial, trivial⟩

theorem a79859 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79859 ⟨trivial, a79858, trivial⟩

theorem a79860 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1996.g79860 ⟨trivial, trivial, trivial, trivial⟩

theorem a79861 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79861 ⟨trivial, a79860, trivial⟩

theorem a79862 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1996.g79862 ⟨trivial, trivial, trivial, trivial⟩

theorem a79863 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79863 ⟨trivial, a79862, trivial⟩

theorem a79864 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79864 ⟨trivial, a79863, trivial⟩

theorem a79865 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1996.g79865 ⟨trivial, a79864, a79861, trivial⟩

theorem a79866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1996.g79866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79867 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1996.g79867 ⟨a79866, trivial, trivial⟩

theorem a79868 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1996.g79868 ⟨trivial, trivial, a79867, trivial⟩

theorem a79869 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79869 ⟨trivial, a79868, trivial⟩

theorem a79870 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1996.g79870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79871 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1996.g79871 ⟨trivial, trivial, trivial, trivial⟩

theorem a79872 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79872 ⟨trivial, a79871, trivial⟩

theorem a79873 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1996.g79873 ⟨trivial, a79872, trivial, trivial⟩

theorem a79874 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 446 Block1996.g79874 ⟨trivial, trivial, a79873, trivial, trivial, trivial, trivial, trivial, a79870, trivial⟩

theorem a79875 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1996.g79875 ⟨a79874, a79869, a79865, a79859, trivial, trivial, a79857, trivial⟩

theorem a79876 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1996.g79876 ⟨a79875, trivial, trivial, trivial⟩

theorem a79877 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1996.g79877 ⟨trivial, a79876, trivial⟩

theorem a79878 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1996.g79878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79879 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1996.g79879 ⟨a79878, trivial, trivial, trivial, trivial⟩

theorem a79880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1997.g79880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79881 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1997.g79881 ⟨a79880, trivial, trivial⟩

theorem a79882 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1997.g79882 ⟨trivial, trivial, a79881, trivial⟩

theorem a79883 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79883 ⟨trivial, a79882, trivial⟩

theorem a79884 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1997.g79884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79885 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1997.g79885 ⟨a79884, a79883, trivial, trivial, trivial⟩

theorem a79886 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79886 ⟨trivial, a79885, trivial⟩

theorem a79887 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1997.g79887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79888 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1997.g79888 ⟨a79887, a79886, trivial, trivial, trivial, trivial, a79879, trivial⟩

theorem a79889 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1997.g79889 ⟨a79888, a79877, a79853, trivial, trivial⟩

theorem a79890 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1997.g79890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79891 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79891 ⟨trivial, a79890, trivial⟩

theorem a79892 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1997.g79892 ⟨a79891, a79889, trivial⟩

theorem a79893 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1997.g79893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1997.g79894 ⟨a79893, trivial, trivial, trivial⟩

theorem a79895 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79895 ⟨trivial, a79894, trivial⟩

theorem a79896 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1997.g79896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79897 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1997.g79897 ⟨a79896, a79895, trivial, trivial, trivial⟩

theorem a79898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1997.g79898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79899 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1997.g79899 ⟨a79898, trivial, trivial⟩

theorem a79900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79900 ⟨trivial, a79899, trivial⟩

theorem a79901 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1997.g79901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79902 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1997.g79902 ⟨a79901, trivial, trivial⟩

theorem a79903 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79903 ⟨trivial, a79902, trivial⟩

theorem a79904 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79904 ⟨trivial, a79903, trivial⟩

theorem a79905 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1997.g79905 ⟨trivial, a79904, a79900, trivial⟩

theorem a79906 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1997.g79906 ⟨trivial, trivial, trivial, trivial⟩

theorem a79907 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1997.g79907 ⟨trivial, trivial, a79906, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79908 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1997.g79908 ⟨a79907, trivial, a79905, trivial, trivial⟩

theorem a79909 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79909 ⟨trivial, a79908, trivial⟩

theorem a79910 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1997.g79910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79911 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79911 ⟨trivial, a79910, trivial⟩

theorem a79912 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1997.g79912 ⟨trivial, a79911, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79913 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1997.g79913 ⟨a79912, a79909, trivial, trivial, trivial, trivial⟩

theorem a79914 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79914 ⟨trivial, a79913, trivial⟩

theorem a79915 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1997.g79915 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79916 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1997.g79916 ⟨trivial, trivial, trivial, trivial⟩

theorem a79917 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block1997.g79917 ⟨trivial, trivial, a79916, trivial, trivial, trivial⟩

theorem a79918 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1997.g79918 ⟨trivial, a79917, trivial⟩

theorem a79919 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1997.g79919 ⟨trivial, a79918, trivial, trivial, trivial, trivial, trivial⟩

theorem a79920 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1998.g79920 ⟨a79919, trivial⟩

theorem a79921 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1998.g79921 ⟨trivial, a79920, trivial, trivial, trivial, a79915, trivial⟩

theorem a79922 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1998.g79922 ⟨a79921, a79914, trivial, trivial, trivial, a79897, trivial⟩

theorem a79923 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1998.g79923 ⟨a79922, a79892, trivial, trivial, a79852, trivial⟩

theorem a79924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1998.g79924 ⟨a79923, trivial, trivial, a79825, trivial⟩

theorem a79925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1998.g79925 ⟨a79924, a79783, trivial⟩

theorem a79926 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1998.g79926 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79927 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79927 ⟨trivial, a79926, trivial⟩

theorem a79928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1998.g79928 ⟨trivial, a79927, trivial, trivial, trivial, trivial, trivial⟩

theorem a79929 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1998.g79929 ⟨a79928, trivial, trivial⟩

theorem a79930 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79930 ⟨trivial, a79929, trivial⟩

theorem a79931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1998.g79931 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79932 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1998.g79932 ⟨a79931, a79930, trivial⟩

theorem a79933 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1998.g79933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1998.g79934 ⟨a79933, trivial, a79932, trivial⟩

theorem a79935 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1998.g79935 ⟨trivial, trivial, trivial⟩

theorem a79936 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1998.g79936 ⟨trivial, a79935, trivial, trivial, trivial⟩

theorem a79937 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79937 ⟨trivial, a79936, trivial⟩

theorem a79938 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1998.g79938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1998.g79939 ⟨a79938, trivial, trivial, trivial, trivial⟩

theorem a79940 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79940 ⟨trivial, a79939, trivial⟩

theorem a79941 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1998.g79941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79942 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1998.g79942 ⟨a79941, a79940, trivial, trivial⟩

theorem a79943 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79943 ⟨trivial, a79942, trivial⟩

theorem a79944 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79944 ⟨trivial, a79943, trivial⟩

theorem a79945 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1998.g79945 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79946 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1998.g79946 ⟨a79945, a79944, trivial⟩

theorem a79947 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79947 ⟨trivial, a79946, trivial⟩

theorem a79948 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1998.g79948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79949 ⟨trivial, a79948, trivial⟩

theorem a79950 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1998.g79950 ⟨trivial, a79949, trivial, trivial⟩

theorem a79951 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79951 ⟨trivial, a79950, trivial⟩

theorem a79952 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1998.g79952 ⟨trivial, trivial, a79951, trivial⟩

theorem a79953 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1998.g79953 ⟨trivial, trivial, trivial, a79952, trivial⟩

theorem a79954 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1998.g79954 ⟨trivial, trivial, trivial⟩

theorem a79955 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1998.g79955 ⟨trivial, trivial, trivial⟩

theorem a79956 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1998.g79956 ⟨trivial, a79955, trivial, trivial, trivial⟩

theorem a79957 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79957 ⟨trivial, a79956, trivial⟩

theorem a79958 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1998.g79958 ⟨trivial, a79957, trivial⟩

theorem a79959 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1998.g79959 ⟨trivial, trivial, a79958, trivial⟩

theorem a79960 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79960 ⟨trivial, a79959, trivial⟩

theorem a79961 : GoodAt (mkPar 12 5) tab12 [9, 5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1999.g79961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79962 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 238 Block1999.g79962 ⟨a79961, a79960, trivial, trivial, trivial, a79954, trivial, trivial, trivial, a79953, trivial⟩

theorem a79963 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1999.g79963 ⟨a79962, a79947, a79937, trivial, trivial, a79934, trivial⟩

theorem a79964 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1999.g79964 ⟨a79963, trivial, trivial⟩

theorem a79965 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1999.g79965 ⟨trivial, trivial, trivial⟩

theorem a79966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1999.g79966 ⟨trivial, trivial, a79965, trivial⟩

theorem a79967 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1999.g79967 ⟨trivial, trivial, trivial, trivial⟩

theorem a79968 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79968 ⟨trivial, a79967, trivial⟩

theorem a79969 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79969 ⟨trivial, a79968, trivial⟩

theorem a79970 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1999.g79970 ⟨trivial, trivial, trivial, trivial⟩

theorem a79971 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79971 ⟨trivial, a79970, trivial⟩

theorem a79972 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1999.g79972 ⟨trivial, a79971, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1999.g79973 ⟨a79972, a79969, trivial, trivial, trivial, a79966, trivial⟩

theorem a79974 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1999.g79974 ⟨a79973, trivial, trivial⟩

theorem a79975 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79975 ⟨trivial, a79974, trivial⟩

theorem a79976 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1999.g79976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79977 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1999.g79977 ⟨a79976, a79975, trivial, trivial⟩

theorem a79978 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1999.g79978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79979 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79979 ⟨trivial, a79978, trivial⟩

theorem a79980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1999.g79980 ⟨trivial, a79979, trivial, trivial, trivial, trivial, trivial⟩

theorem a79981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1999.g79981 ⟨a79980, trivial, trivial⟩

theorem a79982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79982 ⟨trivial, a79981, trivial⟩

theorem a79983 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1999.g79983 ⟨trivial, trivial, trivial, trivial⟩

theorem a79984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79984 ⟨trivial, a79983, trivial⟩

theorem a79985 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1999.g79985 ⟨trivial, trivial, trivial, trivial, a79984, trivial⟩

theorem a79986 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1999.g79986 ⟨a79985, a79982, trivial⟩

theorem a79987 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1999.g79987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1999.g79988 ⟨a79987, trivial, a79986, trivial⟩

theorem a79989 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1999.g79989 ⟨trivial, trivial, trivial⟩

theorem a79990 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79990 ⟨trivial, a79989, trivial⟩

theorem a79991 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1999.g79991 ⟨trivial, a79990, trivial, trivial, trivial⟩

theorem a79992 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79992 ⟨trivial, a79991, trivial⟩

theorem a79993 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1999.g79993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79994 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1999.g79994 ⟨a79993, trivial, trivial, trivial, trivial⟩

theorem a79995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79995 ⟨trivial, a79994, trivial⟩

theorem a79996 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1999.g79996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1999.g79997 ⟨a79996, a79995, trivial, trivial⟩

theorem a79998 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1999.g79998 ⟨trivial, a79997, trivial⟩

theorem a79999 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1999.g79999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
