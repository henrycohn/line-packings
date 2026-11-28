module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0896
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0897
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0898
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0899
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0223

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a35840 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0896.g35840 ⟨a35839, a35838, trivial, trivial, trivial, trivial⟩

theorem a35841 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0896.g35841 ⟨a35840, trivial, trivial, trivial⟩

theorem a35842 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0896.g35842 ⟨trivial, trivial, trivial⟩

theorem a35843 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35844 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0896.g35844 ⟨a35843, a35842, trivial, trivial, trivial⟩

theorem a35845 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35845 ⟨trivial, a35844, trivial⟩

theorem a35846 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35847 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0896.g35847 ⟨a35846, a35845, trivial, trivial, trivial, trivial⟩

theorem a35848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0896.g35848 ⟨a35847, a35841, trivial⟩

theorem a35849 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0896.g35849 ⟨trivial, trivial, trivial⟩

theorem a35850 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35851 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35851 ⟨trivial, a35850, trivial⟩

theorem a35852 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0896.g35852 ⟨trivial, a35851, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35853 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0896.g35853 ⟨a35852, trivial, trivial, trivial, a35849, trivial⟩

theorem a35854 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0896.g35854 ⟨a35853, trivial, a35848, trivial⟩

theorem a35855 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0896.g35856 ⟨a35855, trivial, trivial, trivial⟩

theorem a35857 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0896.g35858 ⟨a35857, a35856, trivial⟩

theorem a35859 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0896.g35859 ⟨trivial, trivial, trivial⟩

theorem a35860 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35860 ⟨trivial, a35859, trivial⟩

theorem a35861 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0896.g35862 ⟨a35861, a35860, trivial, a35858, trivial⟩

theorem a35863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35864 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35865 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0896.g35865 ⟨a35864, trivial, trivial, trivial, trivial⟩

theorem a35866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35866 ⟨trivial, a35865, trivial⟩

theorem a35867 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35868 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0896.g35868 ⟨a35867, a35866, a35863, trivial⟩

theorem a35869 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0896.g35869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35870 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0896.g35870 ⟨a35869, trivial, a35868, trivial⟩

theorem a35871 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35871 ⟨trivial, a35870, trivial⟩

theorem a35872 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0896.g35872 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35873 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35874 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35875 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35875 ⟨trivial, a35874, trivial⟩

theorem a35876 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0896.g35876 ⟨trivial, a35875, trivial, a35873, trivial⟩

theorem a35877 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35877 ⟨trivial, a35876, trivial⟩

theorem a35878 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0896.g35878 ⟨trivial, a35877, trivial, trivial, trivial, trivial, trivial, a35872, trivial⟩

theorem a35879 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0896.g35879 ⟨a35878, a35871, trivial, trivial, trivial, a35862, trivial⟩

theorem a35880 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0897.g35880 ⟨a35879, a35854, trivial⟩

theorem a35881 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0897.g35881 ⟨trivial, trivial, trivial⟩

theorem a35882 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35882 ⟨trivial, a35881, trivial⟩

theorem a35883 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0897.g35883 ⟨a35882, a35880, trivial⟩

theorem a35884 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0897.g35884 ⟨trivial, trivial, trivial⟩

theorem a35885 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0897.g35885 ⟨trivial, a35884, trivial, trivial, trivial, trivial, trivial⟩

theorem a35886 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0897.g35886 ⟨a35885, trivial, trivial, trivial⟩

theorem a35887 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35887 ⟨trivial, a35886, trivial⟩

theorem a35888 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0897.g35888 ⟨trivial, trivial, a35887, trivial⟩

theorem a35889 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0897.g35889 ⟨trivial, trivial, trivial⟩

theorem a35890 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0897.g35890 ⟨trivial, a35889, trivial, trivial, trivial, trivial, trivial⟩

theorem a35891 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0897.g35891 ⟨a35890, a35888, trivial⟩

theorem a35892 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0897.g35892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0897.g35893 ⟨a35892, trivial, trivial, trivial, trivial⟩

theorem a35894 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0897.g35894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35895 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0897.g35895 ⟨a35894, a35893, trivial⟩

theorem a35896 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35896 ⟨trivial, trivial, trivial, trivial⟩

theorem a35897 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35897 ⟨trivial, a35896, trivial⟩

theorem a35898 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0897.g35898 ⟨trivial, a35897, trivial, trivial, trivial, trivial, trivial⟩

theorem a35899 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0897.g35899 ⟨a35898, trivial, a35895, trivial⟩

theorem a35900 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0897.g35900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0897.g35901 ⟨a35900, trivial, trivial, trivial, trivial⟩

theorem a35902 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0897.g35902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35903 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0897.g35903 ⟨a35902, a35901, trivial⟩

theorem a35904 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0897.g35904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35905 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0897.g35905 ⟨a35904, trivial, a35903, trivial⟩

theorem a35906 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35906 ⟨trivial, a35905, trivial⟩

theorem a35907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35908 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35908 ⟨trivial, trivial, trivial, trivial⟩

theorem a35909 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35909 ⟨trivial, trivial, trivial, trivial⟩

theorem a35910 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35910 ⟨trivial, a35909, trivial⟩

theorem a35911 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0897.g35911 ⟨trivial, a35910, trivial, a35908, trivial⟩

theorem a35912 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35912 ⟨trivial, a35911, trivial⟩

theorem a35913 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0897.g35913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35914 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0897.g35914 ⟨a35913, a35912, trivial, trivial, trivial, trivial, a35907, trivial⟩

theorem a35915 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0897.g35915 ⟨a35914, a35906, a35899, trivial⟩

theorem a35916 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35916 ⟨trivial, a35915, trivial⟩

theorem a35917 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35917 ⟨trivial, trivial, trivial, trivial⟩

theorem a35918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35918 ⟨trivial, trivial, trivial, trivial⟩

theorem a35919 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35919 ⟨trivial, a35918, trivial⟩

theorem a35920 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0898.g35920 ⟨trivial, a35919, trivial, trivial, trivial⟩

theorem a35921 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0898.g35921 ⟨trivial, trivial, trivial, trivial⟩

theorem a35922 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0898.g35922 ⟨trivial, trivial, trivial, trivial⟩

theorem a35923 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35923 ⟨trivial, a35922, trivial⟩

theorem a35924 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0898.g35924 ⟨trivial, a35923, trivial, a35921, trivial⟩

theorem a35925 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35925 ⟨trivial, a35924, trivial⟩

theorem a35926 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0898.g35926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35927 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0898.g35927 ⟨a35926, a35925, trivial, a35920, trivial⟩

theorem a35928 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0898.g35928 ⟨a35927, trivial⟩

theorem a35929 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0898.g35929 ⟨trivial, a35928, trivial, trivial, trivial, a35917, trivial⟩

theorem a35930 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0898.g35930 ⟨a35929, a35916, trivial, trivial, trivial, a35891, trivial⟩

theorem a35931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0898.g35931 ⟨a35930, a35883, trivial, trivial⟩

theorem a35932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0898.g35932 ⟨a35931, trivial, trivial⟩

theorem a35933 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0898.g35933 ⟨trivial, trivial, trivial⟩

theorem a35934 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0898.g35934 ⟨trivial, trivial, a35933, trivial⟩

theorem a35935 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0898.g35935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35936 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0898.g35936 ⟨a35935, a35934, trivial⟩

theorem a35937 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35937 ⟨trivial, a35936, trivial⟩

theorem a35938 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0898.g35938 ⟨trivial, a35937, trivial, trivial, trivial, trivial⟩

theorem a35939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0898.g35939 ⟨a35938, trivial, trivial⟩

theorem a35940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0898.g35940 ⟨trivial, trivial, trivial⟩

theorem a35941 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35941 ⟨trivial, a35940, trivial⟩

theorem a35942 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0898.g35942 ⟨trivial, a35941, trivial, trivial⟩

theorem a35943 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0898.g35943 ⟨trivial, trivial, trivial, trivial⟩

theorem a35944 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0898.g35944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35945 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0898.g35945 ⟨a35944, trivial, a35943, trivial⟩

theorem a35946 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35946 ⟨trivial, a35945, trivial⟩

theorem a35947 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0898.g35947 ⟨trivial, a35946, trivial, trivial, trivial⟩

theorem a35948 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35948 ⟨trivial, a35947, trivial⟩

theorem a35949 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0898.g35949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35950 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35950 ⟨trivial, a35949, trivial⟩

theorem a35951 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0898.g35951 ⟨trivial, a35950, trivial, trivial, trivial, trivial⟩

theorem a35952 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35952 ⟨trivial, a35951, trivial⟩

theorem a35953 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0898.g35953 ⟨trivial, a35952, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35954 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0898.g35954 ⟨a35953, a35948, trivial, trivial, a35942, trivial⟩

theorem a35955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0898.g35955 ⟨a35954, trivial, trivial, a35939, trivial⟩

theorem a35956 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0898.g35956 ⟨a35955, a35932, trivial⟩

theorem a35957 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0898.g35957 ⟨trivial, trivial, trivial⟩

theorem a35958 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0898.g35958 ⟨trivial, trivial, trivial⟩

theorem a35959 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35959 ⟨trivial, a35958, trivial⟩

theorem a35960 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0899.g35960 ⟨trivial, a35959, trivial, trivial⟩

theorem a35961 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0899.g35961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35962 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0899.g35962 ⟨a35961, trivial, trivial, trivial⟩

theorem a35963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35963 ⟨trivial, a35962, trivial⟩

theorem a35964 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0899.g35964 ⟨trivial, trivial, a35963, trivial⟩

theorem a35965 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0899.g35965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35966 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0899.g35966 ⟨a35965, a35964, trivial⟩

theorem a35967 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35967 ⟨trivial, a35966, trivial⟩

theorem a35968 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0899.g35968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0899.g35969 ⟨a35968, a35967, a35960, trivial, trivial, a35957, trivial⟩

theorem a35970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0899.g35970 ⟨a35969, trivial, trivial⟩

theorem a35971 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35971 ⟨trivial, trivial, trivial, trivial⟩

theorem a35972 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35972 ⟨trivial, a35971, trivial⟩

theorem a35973 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35973 ⟨trivial, a35972, trivial⟩

theorem a35974 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0899.g35974 ⟨trivial, a35973, trivial, trivial, trivial, trivial⟩

theorem a35975 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0899.g35975 ⟨a35974, trivial, trivial⟩

theorem a35976 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35976 ⟨trivial, a35975, trivial⟩

theorem a35977 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35977 ⟨trivial, trivial, trivial, trivial⟩

theorem a35978 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35978 ⟨trivial, trivial, trivial, trivial⟩

theorem a35979 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35979 ⟨trivial, a35978, trivial⟩

theorem a35980 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0899.g35980 ⟨trivial, a35979, trivial, trivial, trivial, a35977, trivial⟩

theorem a35981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0899.g35981 ⟨a35980, a35976, a35970, trivial⟩

theorem a35982 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0899.g35982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35983 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0899.g35983 ⟨a35982, trivial, trivial, trivial, trivial⟩

theorem a35984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0899.g35984 ⟨a35983, trivial, trivial, trivial⟩

theorem a35985 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35985 ⟨trivial, a35984, trivial⟩

theorem a35986 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0899.g35986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35987 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0899.g35987 ⟨a35986, trivial, trivial, trivial⟩

theorem a35988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0899.g35988 ⟨a35987, trivial, trivial⟩

theorem a35989 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0899.g35989 ⟨trivial, trivial, trivial⟩

theorem a35990 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0899.g35990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35991 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0899.g35991 ⟨a35990, trivial, trivial, trivial, a35989, trivial⟩

theorem a35992 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0899.g35992 ⟨a35991, a35988, a35985, trivial⟩

theorem a35993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0899.g35993 ⟨trivial, trivial, trivial⟩

theorem a35994 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0899.g35994 ⟨trivial, trivial, trivial⟩

theorem a35995 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0899.g35995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35996 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0899.g35996 ⟨a35995, a35994, trivial, a35993, trivial⟩

theorem a35997 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0899.g35997 ⟨trivial, trivial, trivial⟩

theorem a35998 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35998 ⟨trivial, trivial, trivial, trivial⟩

theorem a35999 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35999 ⟨trivial, a35998, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
