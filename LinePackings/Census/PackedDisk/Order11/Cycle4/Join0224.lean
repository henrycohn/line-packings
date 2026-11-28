module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0896
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0897
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0898
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0899
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0223

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a35840 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35841 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35842 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0896.g35842 ⟨a35841, a35840, a35839, a35838, trivial⟩

theorem a35843 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35844 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0896.g35844 ⟨trivial, trivial, a35843, trivial⟩

theorem a35845 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0896.g35845 ⟨trivial, trivial, a35844, trivial, trivial⟩

theorem a35846 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35847 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35848 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35849 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0896.g35849 ⟨trivial, trivial, trivial, a35848, trivial⟩

theorem a35850 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35850 ⟨trivial, a35849, trivial⟩

theorem a35851 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0896.g35851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35852 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0896.g35852 ⟨a35851, a35850, trivial, trivial, a35847, trivial⟩

theorem a35853 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35853 ⟨trivial, a35852, trivial⟩

theorem a35854 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0896.g35854 ⟨trivial, a35853, a35846, trivial⟩

theorem a35855 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35856 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35856 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35857 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35858 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0896.g35858 ⟨trivial, trivial, trivial, a35857, trivial⟩

theorem a35859 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35859 ⟨trivial, a35858, trivial⟩

theorem a35860 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0896.g35860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35861 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0896.g35861 ⟨a35860, a35859, a35856, trivial, a35855, trivial⟩

theorem a35862 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35862 ⟨trivial, a35861, trivial⟩

theorem a35863 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35864 : GoodAt (mkPar 11 4) tab11 [7, 7, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0896.g35864 ⟨trivial, trivial, trivial⟩

theorem a35865 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0896.g35865 ⟨trivial, a35864, trivial, trivial, trivial, trivial, trivial, trivial, a35863, trivial⟩

theorem a35866 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0896.g35866 ⟨a35865, a35862, a35854, a35845, trivial, trivial, trivial, a35842, trivial⟩

theorem a35867 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0896.g35867 ⟨a35866, a35835, a35782, a35773, a35772, trivial⟩

theorem a35868 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35869 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 1, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35870 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 1, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35870 ⟨trivial, a35869, trivial⟩

theorem a35871 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0896.g35871 ⟨trivial, a35870, trivial, trivial⟩

theorem a35872 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0896.g35872 ⟨trivial, a35871, trivial, trivial, a35868, trivial⟩

theorem a35873 : GoodAt (mkPar 11 4) tab11 [1, 4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35873 ⟨trivial, a35872, trivial⟩

theorem a35874 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0896.g35874 ⟨a35873, a35867, trivial⟩

theorem a35875 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0896.g35875 ⟨trivial, trivial, trivial, trivial⟩

theorem a35876 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0896.g35876 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35877 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0896.g35877 ⟨trivial, a35876, trivial⟩

theorem a35878 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0896.g35878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35879 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0896.g35879 ⟨a35878, a35877, trivial, a35875, trivial⟩

theorem a35880 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0897.g35880 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35881 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35882 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 3, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35883 : GoodAt (mkPar 11 4) tab11 [2, 1, 3, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35883 ⟨trivial, a35882, trivial⟩

theorem a35884 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0897.g35884 ⟨trivial, a35883, trivial, a35881, trivial⟩

theorem a35885 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0897.g35885 ⟨trivial, trivial, a35884, trivial, trivial⟩

theorem a35886 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0897.g35886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35887 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0897.g35887 ⟨a35886, a35885, a35880, trivial, a35879, trivial⟩

theorem a35888 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0897.g35888 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35889 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0897.g35889 ⟨trivial, trivial, a35888, trivial⟩

theorem a35890 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0897.g35890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35891 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35891 ⟨trivial, a35890, trivial⟩

theorem a35892 : GoodAt (mkPar 11 4) tab11 [4, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0897.g35892 ⟨trivial, a35891, a35889, trivial, trivial⟩

theorem a35893 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35893 ⟨trivial, trivial, trivial, trivial⟩

theorem a35894 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35894 ⟨trivial, a35893, trivial⟩

theorem a35895 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0897.g35895 ⟨trivial, a35894, trivial, trivial, trivial, trivial⟩

theorem a35896 : GoodAt (mkPar 11 4) tab11 [5, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0897.g35896 ⟨trivial, trivial, a35895, trivial⟩

theorem a35897 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35897 ⟨trivial, trivial, trivial, trivial⟩

theorem a35898 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35898 ⟨trivial, trivial, trivial, trivial⟩

theorem a35899 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0897.g35899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35900 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0897.g35900 ⟨a35899, a35898, trivial, a35897, trivial⟩

theorem a35901 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0897.g35901 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35902 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35902 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35903 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0897.g35903 ⟨trivial, trivial, a35902, trivial⟩

theorem a35904 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35905 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35905 ⟨trivial, a35904, trivial⟩

theorem a35906 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0897.g35906 ⟨trivial, a35905, a35903, trivial, trivial⟩

theorem a35907 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0897.g35907 ⟨trivial, trivial, trivial, trivial⟩

theorem a35908 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0897.g35908 ⟨trivial, trivial, trivial⟩

theorem a35909 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0897.g35909 ⟨trivial, a35908, trivial, a35907, trivial⟩

theorem a35910 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35911 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0897.g35911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35912 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0897.g35912 ⟨a35911, a35910, trivial, a35909, trivial⟩

theorem a35913 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35913 ⟨trivial, a35912, trivial⟩

theorem a35914 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0897.g35914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35915 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0897.g35915 ⟨a35914, a35913, a35906, a35901, trivial, a35900, trivial⟩

theorem a35916 : GoodAt (mkPar 11 4) tab11 [6, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0897.g35916 ⟨trivial, a35915, trivial⟩

theorem a35917 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0897.g35917 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35918 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 9, 7, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0897.g35918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35919 : GoodAt (mkPar 11 4) tab11 [5, 0, 9, 7, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0897.g35919 ⟨a35918, trivial⟩

theorem a35920 : GoodAt (mkPar 11 4) tab11 [0, 9, 7, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0898.g35920 ⟨a35919, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35921 : GoodAt (mkPar 11 4) tab11 [9, 7, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0898.g35921 ⟨a35920, trivial⟩

theorem a35922 : GoodAt (mkPar 11 4) tab11 [7, 5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 10 510 Block0898.g35922 ⟨a35921, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a35917, trivial⟩

theorem a35923 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0898.g35923 ⟨a35922, a35916, a35896, a35892, trivial, trivial, trivial, a35887, trivial⟩

theorem a35924 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 0 Block0898.g35924 ⟨a35923, a35874, a35729, a35700, a35691, a35689, trivial⟩

theorem a35925 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0898.g35925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35926 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0898.g35926 ⟨trivial, trivial, trivial, a35925, trivial⟩

theorem a35927 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0898.g35927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35928 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35928 ⟨trivial, a35927, trivial⟩

theorem a35929 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0898.g35929 ⟨trivial, trivial, a35928, trivial⟩

theorem a35930 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0898.g35930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35931 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0898.g35931 ⟨a35930, trivial, trivial⟩

theorem a35932 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35932 ⟨trivial, a35931, trivial⟩

theorem a35933 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0898.g35933 ⟨trivial, a35932, a35929, trivial⟩

theorem a35934 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0898.g35934 ⟨trivial, trivial, trivial⟩

theorem a35935 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0898.g35935 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35936 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0898.g35936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35937 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0898.g35937 ⟨trivial, trivial, trivial, trivial⟩

theorem a35938 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0898.g35938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35939 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0898.g35939 ⟨trivial, trivial, trivial, a35938, trivial⟩

theorem a35940 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35940 ⟨trivial, a35939, trivial⟩

theorem a35941 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0898.g35941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35942 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0898.g35942 ⟨a35941, a35940, a35937, a35936, a35935, trivial, trivial⟩

theorem a35943 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0898.g35943 ⟨a35942, a35934, a35933, a35926, trivial⟩

theorem a35944 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0898.g35944 ⟨trivial, trivial, trivial, trivial⟩

theorem a35945 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0898.g35945 ⟨trivial, trivial, a35944, trivial⟩

theorem a35946 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0898.g35946 ⟨trivial, trivial, trivial, trivial⟩

theorem a35947 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35947 ⟨trivial, a35946, trivial⟩

theorem a35948 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0898.g35948 ⟨trivial, a35947, a35945, trivial⟩

theorem a35949 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0898.g35949 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35950 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35950 ⟨trivial, a35949, trivial⟩

theorem a35951 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0898.g35951 ⟨a35950, trivial⟩

theorem a35952 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0898.g35952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35953 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0898.g35953 ⟨trivial, a35952, trivial⟩

theorem a35954 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0898.g35954 ⟨trivial, a35953, trivial, trivial⟩

theorem a35955 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0898.g35955 ⟨a35954, a35951, trivial⟩

theorem a35956 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0898.g35956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35957 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0898.g35957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35958 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0898.g35958 ⟨trivial, trivial, a35957, trivial⟩

theorem a35959 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0898.g35959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35960 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0899.g35960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35961 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0899.g35961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35962 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0899.g35962 ⟨trivial, trivial, trivial, a35961, trivial⟩

theorem a35963 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35963 ⟨trivial, a35962, trivial⟩

theorem a35964 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0899.g35964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35965 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0899.g35965 ⟨a35964, a35963, a35960, a35959, trivial, trivial, trivial⟩

theorem a35966 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35966 ⟨trivial, a35965, trivial⟩

theorem a35967 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0899.g35967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35968 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0899.g35968 ⟨a35967, trivial⟩

theorem a35969 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 63 Block0899.g35969 ⟨a35968, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35970 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0899.g35970 ⟨a35969, a35966, a35958, a35956, trivial, trivial, trivial⟩

theorem a35971 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0899.g35971 ⟨a35970, a35955, a35948, a35943, trivial⟩

theorem a35972 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0899.g35972 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35973 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35973 ⟨trivial, trivial, trivial, trivial⟩

theorem a35974 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35974 ⟨trivial, a35973, trivial⟩

theorem a35975 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35975 ⟨trivial, trivial, trivial, trivial⟩

theorem a35976 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0899.g35976 ⟨trivial, trivial, a35975, trivial⟩

theorem a35977 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0899.g35977 ⟨trivial, trivial, a35976, trivial⟩

theorem a35978 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35978 ⟨trivial, trivial, trivial, trivial⟩

theorem a35979 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0899.g35979 ⟨trivial, trivial, a35978, trivial⟩

theorem a35980 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35980 ⟨trivial, a35979, trivial⟩

theorem a35981 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0899.g35981 ⟨trivial, a35980, a35977, a35974, trivial⟩

theorem a35982 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35982 ⟨trivial, trivial, trivial, trivial⟩

theorem a35983 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0899.g35983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35984 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35984 ⟨trivial, a35983, trivial⟩

theorem a35985 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35985 ⟨trivial, a35984, trivial⟩

theorem a35986 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35986 ⟨trivial, a35985, trivial⟩

theorem a35987 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35987 ⟨trivial, trivial, trivial, trivial⟩

theorem a35988 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 55 Block0899.g35988 ⟨trivial, trivial, a35987, trivial, trivial, trivial, trivial⟩

theorem a35989 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0899.g35989 ⟨a35988, a35986, a35982, trivial, trivial⟩

theorem a35990 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35990 ⟨trivial, trivial, trivial, trivial⟩

theorem a35991 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0899.g35991 ⟨trivial, a35990, trivial⟩

theorem a35992 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0899.g35992 ⟨trivial, a35991, trivial, trivial⟩

theorem a35993 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0899.g35993 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35994 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0899.g35994 ⟨trivial, trivial, trivial, trivial⟩

theorem a35995 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0899.g35995 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35996 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0899.g35996 ⟨a35995, trivial⟩

theorem a35997 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 38 Block0899.g35997 ⟨trivial, a35996, a35994, trivial, trivial, a35993, trivial⟩

theorem a35998 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0899.g35998 ⟨a35997, a35992, a35989, trivial⟩

theorem a35999 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 4, 5, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0899.g35999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
