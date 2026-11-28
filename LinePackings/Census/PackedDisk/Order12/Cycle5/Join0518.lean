module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2072
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2073
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2074
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2075
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0517

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a82880 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82880 ⟨trivial, a82879, trivial⟩

theorem a82881 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82881 ⟨trivial, a82880, trivial⟩

theorem a82882 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2072.g82882 ⟨trivial, trivial, trivial⟩

theorem a82883 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82883 ⟨trivial, a82882, trivial⟩

theorem a82884 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2072.g82884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82885 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2072.g82885 ⟨a82884, a82883, trivial, trivial, trivial⟩

theorem a82886 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82886 ⟨trivial, a82885, trivial⟩

theorem a82887 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2072.g82887 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82888 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2072.g82888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a82887, trivial⟩

theorem a82889 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2072.g82889 ⟨a82888, a82886, a82881, trivial, trivial, a82878, trivial⟩

theorem a82890 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2072.g82890 ⟨a82889, a82871, a82861, trivial⟩

theorem a82891 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2072.g82891 ⟨trivial, trivial, trivial, trivial⟩

theorem a82892 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82892 ⟨trivial, a82891, trivial⟩

theorem a82893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2072.g82893 ⟨a82892, a82890, trivial⟩

theorem a82894 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2072.g82894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82895 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2072.g82895 ⟨a82894, trivial, trivial, trivial⟩

theorem a82896 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2072.g82896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82897 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2072.g82897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82898 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2072.g82898 ⟨a82897, trivial, trivial, trivial⟩

theorem a82899 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82899 ⟨trivial, a82898, trivial⟩

theorem a82900 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2072.g82900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82901 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2072.g82901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82902 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82902 ⟨trivial, a82901, trivial⟩

theorem a82903 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2072.g82903 ⟨trivial, a82902, trivial, trivial, trivial, trivial, trivial, a82900, trivial⟩

theorem a82904 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2072.g82904 ⟨a82903, a82899, a82896, a82895, trivial⟩

theorem a82905 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2072.g82905 ⟨trivial, trivial, trivial⟩

theorem a82906 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82906 ⟨trivial, a82905, trivial⟩

theorem a82907 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2072.g82907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82908 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2072.g82908 ⟨a82907, a82906, trivial, trivial, trivial⟩

theorem a82909 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2072.g82909 ⟨trivial, trivial, trivial⟩

theorem a82910 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82910 ⟨trivial, a82909, trivial⟩

theorem a82911 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2072.g82911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2072.g82912 ⟨a82911, a82910, trivial, trivial, trivial⟩

theorem a82913 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82913 ⟨trivial, a82912, trivial⟩

theorem a82914 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2072.g82914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82915 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2072.g82915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a82914, trivial⟩

theorem a82916 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2072.g82916 ⟨a82915, a82913, trivial, a82908, trivial⟩

theorem a82917 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2072.g82917 ⟨trivial, a82916, trivial⟩

theorem a82918 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2072.g82918 ⟨trivial, trivial, trivial⟩

theorem a82919 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2072.g82919 ⟨trivial, a82918, trivial, trivial, trivial, trivial⟩

theorem a82920 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2073.g82920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82921 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82921 ⟨trivial, a82920, trivial⟩

theorem a82922 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2073.g82922 ⟨trivial, a82921, trivial, trivial, trivial, trivial⟩

theorem a82923 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82923 ⟨trivial, a82922, trivial⟩

theorem a82924 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2073.g82924 ⟨trivial, a82923, trivial, trivial, trivial, trivial, trivial, a82919, trivial⟩

theorem a82925 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2073.g82925 ⟨a82924, a82917, trivial, trivial, trivial, a82904, trivial⟩

theorem a82926 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2073.g82926 ⟨a82925, a82893, a82848, trivial⟩

theorem a82927 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2073.g82927 ⟨a82926, trivial⟩

theorem a82928 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2073.g82928 ⟨trivial, trivial, trivial, trivial⟩

theorem a82929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2073.g82929 ⟨trivial, trivial, trivial, trivial⟩

theorem a82930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82930 ⟨trivial, a82929, trivial⟩

theorem a82931 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2073.g82931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82932 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2073.g82932 ⟨a82931, a82930, a82928, trivial⟩

theorem a82933 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2073.g82933 ⟨a82932, trivial⟩

theorem a82934 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2073.g82934 ⟨a82933, a82927, trivial⟩

theorem a82935 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2073.g82935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82936 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2073.g82936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82937 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2073.g82937 ⟨a82936, a82935, trivial⟩

theorem a82938 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82938 ⟨trivial, a82937, trivial⟩

theorem a82939 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2073.g82939 ⟨trivial, trivial, trivial, trivial⟩

theorem a82940 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82940 ⟨trivial, a82939, trivial⟩

theorem a82941 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2073.g82941 ⟨trivial, a82940, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82942 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2073.g82942 ⟨a82941, a82938, trivial, trivial, trivial, trivial⟩

theorem a82943 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2073.g82943 ⟨a82942, trivial, trivial⟩

theorem a82944 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2073.g82944 ⟨trivial, trivial, trivial⟩

theorem a82945 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82945 ⟨trivial, a82944, trivial⟩

theorem a82946 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2073.g82946 ⟨trivial, a82945, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2073.g82947 ⟨a82946, trivial, trivial⟩

theorem a82948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2073.g82948 ⟨trivial, trivial, trivial, trivial⟩

theorem a82949 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2073.g82949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2073.g82950 ⟨a82949, a82948, trivial⟩

theorem a82951 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82951 ⟨trivial, a82950, trivial⟩

theorem a82952 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2073.g82952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82953 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2073.g82953 ⟨a82952, a82951, trivial, trivial⟩

theorem a82954 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82954 ⟨trivial, a82953, trivial⟩

theorem a82955 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2073.g82955 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82956 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2073.g82956 ⟨trivial, a82955, trivial⟩

theorem a82957 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2073.g82957 ⟨trivial, a82956, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82958 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2073.g82958 ⟨a82957, a82954, trivial, trivial, a82947, trivial⟩

theorem a82959 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2073.g82959 ⟨a82958, a82943, trivial⟩

theorem a82960 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2074.g82960 ⟨trivial, trivial, trivial⟩

theorem a82961 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82961 ⟨trivial, a82960, trivial⟩

theorem a82962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2074.g82962 ⟨trivial, a82961, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82963 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2074.g82963 ⟨a82962, trivial, trivial⟩

theorem a82964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2074.g82964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2074.g82965 ⟨a82964, trivial, trivial⟩

theorem a82966 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82966 ⟨trivial, a82965, trivial⟩

theorem a82967 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2074.g82967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82968 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2074.g82968 ⟨a82967, a82966, a82963, trivial⟩

theorem a82969 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2074.g82969 ⟨trivial, trivial, trivial, trivial⟩

theorem a82970 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2074.g82970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2074.g82971 ⟨a82970, a82969, trivial⟩

theorem a82972 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82972 ⟨trivial, a82971, trivial⟩

theorem a82973 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2074.g82973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82974 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2074.g82974 ⟨a82973, a82972, trivial, trivial⟩

theorem a82975 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2074.g82975 ⟨trivial, trivial, trivial⟩

theorem a82976 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82976 ⟨trivial, a82975, trivial⟩

theorem a82977 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2074.g82977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2074.g82978 ⟨a82977, a82976, trivial, trivial⟩

theorem a82979 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82979 ⟨trivial, a82978, trivial⟩

theorem a82980 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2074.g82980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82981 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2074.g82981 ⟨a82980, a82979, a82974, trivial⟩

theorem a82982 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82982 ⟨trivial, a82981, trivial⟩

theorem a82983 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2074.g82983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82984 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2074.g82984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82985 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2074.g82985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82986 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82986 ⟨trivial, a82985, trivial⟩

theorem a82987 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2074.g82987 ⟨trivial, a82986, trivial, a82984, trivial⟩

theorem a82988 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82988 ⟨trivial, a82987, trivial⟩

theorem a82989 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2074.g82989 ⟨trivial, a82988, trivial, trivial, trivial, trivial, trivial, a82983, trivial⟩

theorem a82990 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2074.g82990 ⟨a82989, a82982, trivial, trivial, a82968, trivial⟩

theorem a82991 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2074.g82991 ⟨a82990, a82959, trivial⟩

theorem a82992 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2074.g82992 ⟨trivial, trivial, trivial⟩

theorem a82993 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2074.g82993 ⟨a82992, trivial⟩

theorem a82994 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2074.g82994 ⟨a82993, a82991, trivial⟩

theorem a82995 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2074.g82995 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82996 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82996 ⟨trivial, a82995, trivial⟩

theorem a82997 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2074.g82997 ⟨trivial, a82996, trivial⟩

theorem a82998 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2074.g82998 ⟨trivial, a82997, trivial, trivial, trivial, trivial⟩

theorem a82999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2074.g82999 ⟨a82998, trivial, trivial⟩

theorem a83000 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2075.g83000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83001 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2075.g83001 ⟨a83000, a82999, trivial⟩

theorem a83002 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2075.g83002 ⟨trivial, trivial, trivial⟩

theorem a83003 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2075.g83003 ⟨trivial, trivial, trivial⟩

theorem a83004 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2075.g83004 ⟨trivial, trivial, trivial⟩

theorem a83005 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83005 ⟨trivial, a83004, trivial⟩

theorem a83006 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2075.g83006 ⟨trivial, a83005, a83003, trivial, trivial, a83002, trivial⟩

theorem a83007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2075.g83007 ⟨a83006, trivial, trivial⟩

theorem a83008 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2075.g83008 ⟨trivial, trivial, trivial, trivial⟩

theorem a83009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2075.g83009 ⟨trivial, trivial, trivial, trivial, a83008, trivial⟩

theorem a83010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2075.g83010 ⟨a83009, a83007, trivial⟩

theorem a83011 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83011 ⟨trivial, a83010, trivial⟩

theorem a83012 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2075.g83012 ⟨trivial, trivial, trivial, trivial⟩

theorem a83013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2075.g83013 ⟨trivial, trivial, trivial⟩

theorem a83014 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83014 ⟨trivial, a83013, trivial⟩

theorem a83015 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2075.g83015 ⟨trivial, a83014, trivial, trivial⟩

theorem a83016 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2075.g83016 ⟨trivial, trivial, a83015, trivial⟩

theorem a83017 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83017 ⟨trivial, a83016, trivial⟩

theorem a83018 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2075.g83018 ⟨trivial, a83017, trivial, trivial, trivial, a83012, trivial⟩

theorem a83019 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2075.g83019 ⟨a83018, a83011, a83001, trivial⟩

theorem a83020 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2075.g83020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83021 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2075.g83021 ⟨a83020, trivial, trivial, trivial⟩

theorem a83022 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2075.g83022 ⟨trivial, trivial, trivial, trivial⟩

theorem a83023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83023 ⟨trivial, a83022, trivial⟩

theorem a83024 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83024 ⟨trivial, a83023, trivial⟩

theorem a83025 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2075.g83025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83026 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2075.g83026 ⟨a83025, a83024, trivial, trivial⟩

theorem a83027 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83027 ⟨trivial, a83026, trivial⟩

theorem a83028 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2075.g83028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83029 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83029 ⟨trivial, a83028, trivial⟩

theorem a83030 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2075.g83030 ⟨trivial, a83029, trivial, trivial, trivial, trivial, trivial⟩

theorem a83031 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2075.g83031 ⟨a83030, a83027, a83021, trivial⟩

theorem a83032 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2075.g83032 ⟨trivial, trivial, trivial, trivial⟩

theorem a83033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83033 ⟨trivial, a83032, trivial⟩

theorem a83034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83034 ⟨trivial, a83033, trivial⟩

theorem a83035 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2075.g83035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83036 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2075.g83036 ⟨a83035, a83034, trivial, trivial⟩

theorem a83037 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2075.g83037 ⟨trivial, trivial, trivial, trivial⟩

theorem a83038 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83038 ⟨trivial, a83037, trivial⟩

theorem a83039 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2075.g83039 ⟨trivial, a83038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
