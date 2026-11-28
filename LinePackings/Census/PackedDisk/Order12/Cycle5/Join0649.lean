module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2596
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2597
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2598
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2599
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0648

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a103840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2596.g103840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103841 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2596.g103841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103842 ⟨trivial, a103841, trivial⟩

theorem a103843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103843 ⟨trivial, a103842, trivial⟩

theorem a103844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2596.g103844 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103845 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2596.g103845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a103844, trivial⟩

theorem a103846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2596.g103846 ⟨a103845, a103843, a103840, trivial⟩

theorem a103847 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103847 ⟨trivial, a103846, trivial⟩

theorem a103848 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103848 ⟨trivial, a103847, trivial⟩

theorem a103849 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2596.g103849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103850 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2596.g103850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103851 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103851 ⟨trivial, a103850, trivial⟩

theorem a103852 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103852 ⟨trivial, a103851, trivial⟩

theorem a103853 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2596.g103853 ⟨trivial, trivial, trivial, trivial⟩

theorem a103854 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2596.g103854 ⟨a103853, trivial⟩

theorem a103855 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2596.g103855 ⟨trivial, a103854, a103852, trivial, trivial, trivial, a103849, trivial⟩

theorem a103856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2596.g103856 ⟨a103855, a103848, trivial, trivial⟩

theorem a103857 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103857 ⟨trivial, a103856, trivial⟩

theorem a103858 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2596.g103858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103859 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2596.g103859 ⟨trivial, trivial, trivial, a103858, trivial⟩

theorem a103860 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2596.g103860 ⟨trivial, trivial, trivial⟩

theorem a103861 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2596.g103861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2596.g103862 ⟨a103861, a103860, trivial, trivial⟩

theorem a103863 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103863 ⟨trivial, a103862, trivial⟩

theorem a103864 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2596.g103864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103865 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2596.g103865 ⟨a103864, a103863, a103859, trivial, trivial⟩

theorem a103866 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2596.g103866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103867 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103867 ⟨trivial, a103866, trivial⟩

theorem a103868 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2596.g103868 ⟨trivial, a103867, trivial, trivial, trivial⟩

theorem a103869 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103869 ⟨trivial, a103868, trivial⟩

theorem a103870 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2596.g103870 ⟨trivial, a103869, trivial, trivial⟩

theorem a103871 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2596.g103871 ⟨trivial, trivial, trivial, trivial⟩

theorem a103872 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2596.g103872 ⟨trivial, trivial, trivial, trivial⟩

theorem a103873 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103873 ⟨trivial, a103872, trivial⟩

theorem a103874 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2596.g103874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103875 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2596.g103875 ⟨a103874, a103873, a103871, trivial, trivial⟩

theorem a103876 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2596.g103876 ⟨trivial, a103875, trivial⟩

theorem a103877 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2596.g103877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103878 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2596.g103878 ⟨a103877, a103876, a103870, trivial, trivial, a103865, trivial⟩

theorem a103879 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2596.g103879 ⟨a103878, a103857, a103839, trivial⟩

theorem a103880 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2597.g103880 ⟨trivial, trivial, trivial, trivial⟩

theorem a103881 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2597.g103881 ⟨trivial, a103880, trivial⟩

theorem a103882 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2597.g103882 ⟨a103881, a103879, trivial⟩

theorem a103883 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2597.g103883 ⟨trivial, trivial, trivial, trivial⟩

theorem a103884 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2597.g103884 ⟨trivial, trivial, a103883, trivial⟩

theorem a103885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2597.g103885 ⟨trivial, trivial, trivial, trivial⟩

theorem a103886 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2597.g103886 ⟨trivial, trivial, a103885, trivial⟩

theorem a103887 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2597.g103887 ⟨trivial, a103886, trivial⟩

theorem a103888 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2597.g103888 ⟨trivial, a103887, a103884, trivial⟩

theorem a103889 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2597.g103889 ⟨a103888, a103882, a103810, trivial⟩

theorem a103890 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2597.g103890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2597.g103891 ⟨a103890, trivial, trivial, trivial⟩

theorem a103892 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2597.g103892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103893 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2597.g103893 ⟨a103892, trivial, trivial, trivial, trivial⟩

theorem a103894 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2597.g103894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2597.g103895 ⟨trivial, a103894, trivial⟩

theorem a103896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2597.g103896 ⟨trivial, a103895, trivial⟩

theorem a103897 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2597.g103897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103898 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2597.g103898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a103897, trivial⟩

theorem a103899 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2597.g103899 ⟨a103898, a103896, a103893, trivial⟩

theorem a103900 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2597.g103900 ⟨trivial, trivial, trivial, trivial⟩

theorem a103901 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2597.g103901 ⟨a103900, trivial, a103899, trivial⟩

theorem a103902 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2597.g103902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2597.g103903 ⟨a103902, a103901, a103891, trivial⟩

theorem a103904 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2597.g103904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103905 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2597.g103905 ⟨trivial, trivial, trivial, trivial⟩

theorem a103906 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2597.g103906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2597.g103907 ⟨a103906, a103905, a103904, trivial⟩

theorem a103908 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2597.g103908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103909 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2597.g103909 ⟨trivial, trivial, trivial, a103908, trivial⟩

theorem a103910 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2597.g103910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103911 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2597.g103911 ⟨trivial, trivial, a103910, trivial⟩

theorem a103912 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2597.g103912 ⟨trivial, trivial, a103911, trivial, trivial⟩

theorem a103913 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2597.g103913 ⟨trivial, trivial, trivial, trivial⟩

theorem a103914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2597.g103914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103915 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2597.g103915 ⟨trivial, trivial, a103914, trivial⟩

theorem a103916 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2597.g103916 ⟨trivial, a103915, trivial⟩

theorem a103917 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2597.g103917 ⟨trivial, a103916, a103913, trivial⟩

theorem a103918 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2597.g103918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103919 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2597.g103919 ⟨a103918, a103917, a103912, a103909, trivial, trivial, a103907, trivial⟩

theorem a103920 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2598.g103920 ⟨a103919, a103903, trivial, trivial⟩

theorem a103921 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2598.g103921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103922 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2598.g103922 ⟨a103921, trivial, trivial, trivial, trivial⟩

theorem a103923 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2598.g103923 ⟨trivial, trivial, trivial⟩

theorem a103924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103924 ⟨trivial, a103923, trivial⟩

theorem a103925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2598.g103925 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103926 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2598.g103926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a103925, trivial⟩

theorem a103927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2598.g103927 ⟨a103926, a103924, a103922, trivial⟩

theorem a103928 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103928 ⟨trivial, a103927, trivial⟩

theorem a103929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103929 ⟨trivial, a103928, trivial⟩

theorem a103930 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2598.g103930 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103931 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2598.g103931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103932 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103932 ⟨trivial, a103931, trivial⟩

theorem a103933 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103933 ⟨trivial, a103932, trivial⟩

theorem a103934 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2598.g103934 ⟨trivial, trivial, trivial, trivial⟩

theorem a103935 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2598.g103935 ⟨a103934, trivial⟩

theorem a103936 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2598.g103936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103937 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2598.g103937 ⟨a103936, a103935, a103933, trivial, trivial, trivial, a103930, trivial⟩

theorem a103938 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2598.g103938 ⟨a103937, a103929, trivial, trivial⟩

theorem a103939 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2598.g103939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2598.g103940 ⟨a103939, trivial, trivial, trivial, trivial⟩

theorem a103941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2598.g103941 ⟨trivial, trivial, trivial⟩

theorem a103942 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2598.g103942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103943 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2598.g103943 ⟨a103942, a103941, a103940, trivial⟩

theorem a103944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103944 ⟨trivial, a103943, trivial⟩

theorem a103945 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103945 ⟨trivial, a103944, trivial⟩

theorem a103946 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2598.g103946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103947 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2598.g103947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103948 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103948 ⟨trivial, a103947, trivial⟩

theorem a103949 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103949 ⟨trivial, a103948, trivial⟩

theorem a103950 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2598.g103950 ⟨trivial, trivial, trivial, trivial⟩

theorem a103951 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103951 ⟨trivial, a103950, trivial⟩

theorem a103952 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2598.g103952 ⟨trivial, a103951, a103949, trivial, trivial, trivial, a103946, trivial⟩

theorem a103953 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2598.g103953 ⟨a103952, a103945, trivial, trivial⟩

theorem a103954 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2598.g103954 ⟨trivial, a103953, trivial⟩

theorem a103955 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2598.g103955 ⟨trivial, trivial, trivial, trivial⟩

theorem a103956 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2598.g103956 ⟨a103955, a103954, a103938, trivial⟩

theorem a103957 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2598.g103957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103958 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2598.g103958 ⟨trivial, trivial, trivial, a103957, trivial⟩

theorem a103959 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2598.g103959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103960 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2599.g103960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2599.g103961 ⟨a103960, trivial, a103959, trivial⟩

theorem a103962 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2599.g103962 ⟨trivial, a103961, trivial⟩

theorem a103963 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2599.g103963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103964 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2599.g103964 ⟨a103963, a103962, a103958, trivial, trivial⟩

theorem a103965 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2599.g103965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103966 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2599.g103966 ⟨trivial, a103965, trivial⟩

theorem a103967 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2599.g103967 ⟨trivial, a103966, trivial, trivial, trivial⟩

theorem a103968 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2599.g103968 ⟨trivial, trivial, a103967, trivial⟩

theorem a103969 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2599.g103969 ⟨trivial, trivial, a103968, trivial, trivial⟩

theorem a103970 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2599.g103970 ⟨trivial, trivial, trivial, trivial⟩

theorem a103971 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2599.g103971 ⟨trivial, a103970, trivial⟩

theorem a103972 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2599.g103972 ⟨trivial, a103971, trivial, trivial, trivial⟩

theorem a103973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2599.g103973 ⟨trivial, trivial, trivial, trivial⟩

theorem a103974 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2599.g103974 ⟨trivial, trivial, trivial, trivial⟩

theorem a103975 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2599.g103975 ⟨trivial, a103974, trivial⟩

theorem a103976 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2599.g103976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103977 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2599.g103977 ⟨a103976, a103975, a103973, trivial, trivial⟩

theorem a103978 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2599.g103978 ⟨trivial, a103977, trivial⟩

theorem a103979 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2599.g103979 ⟨trivial, a103978, a103972, trivial⟩

theorem a103980 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2599.g103980 ⟨trivial, trivial, trivial, trivial⟩

theorem a103981 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2599.g103981 ⟨trivial, a103980, trivial, trivial⟩

theorem a103982 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2599.g103982 ⟨a103981, trivial⟩

theorem a103983 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2599.g103983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103984 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2599.g103984 ⟨a103983, a103982, a103979, a103969, trivial, trivial, a103964, trivial⟩

theorem a103985 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2599.g103985 ⟨a103984, a103956, a103920, trivial⟩

theorem a103986 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2599.g103986 ⟨trivial, trivial, trivial, trivial⟩

theorem a103987 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2599.g103987 ⟨trivial, trivial, trivial, trivial⟩

theorem a103988 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2599.g103988 ⟨trivial, a103987, a103986, trivial⟩

theorem a103989 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2599.g103989 ⟨trivial, a103988, trivial⟩

theorem a103990 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2599.g103990 ⟨a103989, a103985, trivial⟩

theorem a103991 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2599.g103991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103992 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2599.g103992 ⟨trivial, trivial, a103991, trivial, trivial⟩

theorem a103993 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2599.g103993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103994 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2599.g103994 ⟨a103993, a103992, trivial, trivial⟩

theorem a103995 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2599.g103995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103996 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2599.g103996 ⟨trivial, trivial, trivial, a103995, trivial, trivial⟩

theorem a103997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2599.g103997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103998 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2599.g103998 ⟨trivial, trivial, a103997, trivial⟩

theorem a103999 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2599.g103999 ⟨trivial, a103998, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
