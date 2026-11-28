module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2572
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2573
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2574
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2575
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0642

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a102880 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2572.g102880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2572.g102881 ⟨a102880, a102879, trivial, trivial, trivial, a102874, trivial⟩

theorem a102882 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2572.g102882 ⟨a102881, a102873, trivial⟩

theorem a102883 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2572.g102883 ⟨trivial, trivial, trivial, trivial⟩

theorem a102884 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2572.g102884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2572.g102885 ⟨a102884, a102883, trivial, trivial, trivial⟩

theorem a102886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2572.g102886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102887 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102887 ⟨trivial, a102886, trivial⟩

theorem a102888 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2572.g102888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2572.g102889 ⟨a102888, a102887, a102885, trivial⟩

theorem a102890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2572.g102890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2572.g102891 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102892 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102892 ⟨trivial, a102891, trivial⟩

theorem a102893 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2572.g102893 ⟨trivial, a102892, a102890, trivial⟩

theorem a102894 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102894 ⟨trivial, a102893, trivial⟩

theorem a102895 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2572.g102895 ⟨trivial, a102894, trivial, trivial⟩

theorem a102896 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2572.g102896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102897 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102897 ⟨trivial, a102896, trivial⟩

theorem a102898 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2572.g102898 ⟨trivial, a102897, trivial, trivial, trivial, trivial⟩

theorem a102899 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102899 ⟨trivial, a102898, trivial⟩

theorem a102900 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102900 ⟨trivial, a102899, trivial⟩

theorem a102901 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2572.g102901 ⟨trivial, trivial, trivial, trivial⟩

theorem a102902 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2572.g102902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a102901, trivial⟩

theorem a102903 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2572.g102903 ⟨a102902, a102900, a102895, trivial, trivial, a102889, trivial⟩

theorem a102904 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2572.g102904 ⟨a102903, a102882, trivial⟩

theorem a102905 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2572.g102905 ⟨trivial, trivial, trivial⟩

theorem a102906 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102906 ⟨trivial, a102905, trivial⟩

theorem a102907 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2572.g102907 ⟨a102906, a102904, trivial⟩

theorem a102908 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2572.g102908 ⟨trivial, trivial, trivial⟩

theorem a102909 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102909 ⟨trivial, a102908, trivial⟩

theorem a102910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2572.g102910 ⟨trivial, trivial, trivial⟩

theorem a102911 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102911 ⟨trivial, a102910, trivial⟩

theorem a102912 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102912 ⟨trivial, a102911, trivial⟩

theorem a102913 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2572.g102913 ⟨trivial, a102912, a102909, trivial⟩

theorem a102914 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2572.g102914 ⟨a102913, a102907, a102855, trivial⟩

theorem a102915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2572.g102915 ⟨trivial, trivial, trivial, trivial⟩

theorem a102916 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2572.g102916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102917 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102917 ⟨trivial, a102916, trivial⟩

theorem a102918 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2572.g102918 ⟨trivial, a102917, a102915, trivial, trivial⟩

theorem a102919 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2572.g102919 ⟨trivial, a102918, trivial⟩

theorem a102920 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2573.g102920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102921 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102921 ⟨trivial, a102920, trivial⟩

theorem a102922 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102922 ⟨trivial, a102921, trivial⟩

theorem a102923 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2573.g102923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102924 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2573.g102924 ⟨a102923, a102922, a102919, trivial⟩

theorem a102925 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2573.g102925 ⟨trivial, trivial, trivial, trivial⟩

theorem a102926 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2573.g102926 ⟨trivial, trivial, a102925, trivial⟩

theorem a102927 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2573.g102927 ⟨trivial, trivial, a102926, trivial⟩

theorem a102928 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2573.g102928 ⟨trivial, trivial, a102927, trivial, trivial⟩

theorem a102929 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2573.g102929 ⟨trivial, trivial, trivial⟩

theorem a102930 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2573.g102930 ⟨trivial, trivial, a102929, trivial⟩

theorem a102931 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2573.g102931 ⟨trivial, trivial, trivial, trivial⟩

theorem a102932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2573.g102932 ⟨trivial, a102931, trivial, trivial, trivial⟩

theorem a102933 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102933 ⟨trivial, a102932, trivial⟩

theorem a102934 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2573.g102934 ⟨trivial, trivial, trivial, trivial⟩

theorem a102935 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2573.g102935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102936 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2573.g102936 ⟨a102935, a102934, trivial, trivial, trivial⟩

theorem a102937 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2573.g102937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102938 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2573.g102938 ⟨a102937, a102936, trivial⟩

theorem a102939 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102939 ⟨trivial, a102938, trivial⟩

theorem a102940 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2573.g102940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102941 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2573.g102941 ⟨a102940, a102939, a102933, trivial⟩

theorem a102942 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102942 ⟨trivial, a102941, trivial⟩

theorem a102943 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2573.g102943 ⟨trivial, a102942, a102930, trivial⟩

theorem a102944 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2573.g102944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102945 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2573.g102945 ⟨trivial, trivial, a102944, trivial⟩

theorem a102946 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2573.g102946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2573.g102947 ⟨a102946, a102945, trivial, trivial, trivial⟩

theorem a102948 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102948 ⟨trivial, a102947, trivial⟩

theorem a102949 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2573.g102949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102950 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2573.g102950 ⟨a102949, a102948, trivial⟩

theorem a102951 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2573.g102951 ⟨trivial, a102950, trivial⟩

theorem a102952 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2573.g102952 ⟨trivial, trivial, trivial, trivial⟩

theorem a102953 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2573.g102953 ⟨trivial, trivial, trivial, trivial⟩

theorem a102954 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2573.g102954 ⟨a102953, trivial⟩

theorem a102955 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2573.g102955 ⟨a102954, trivial, trivial⟩

theorem a102956 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2573.g102956 ⟨trivial, a102955, trivial, trivial, trivial, trivial, trivial, trivial, a102952, trivial⟩

theorem a102957 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2573.g102957 ⟨a102956, a102951, a102943, a102928, trivial, trivial, trivial, a102924, trivial⟩

theorem a102958 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2573.g102958 ⟨a102957, a102914, a102840, a102828, trivial⟩

theorem a102959 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2573.g102959 ⟨trivial, trivial, trivial⟩

theorem a102960 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102960 ⟨trivial, a102959, trivial⟩

theorem a102961 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102961 ⟨trivial, a102960, trivial⟩

theorem a102962 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2574.g102962 ⟨trivial, a102961, trivial, trivial⟩

theorem a102963 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2574.g102963 ⟨trivial, a102962, trivial, trivial, trivial⟩

theorem a102964 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102964 ⟨trivial, a102963, trivial⟩

theorem a102965 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2574.g102965 ⟨a102964, a102958, trivial⟩

theorem a102966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2574.g102966 ⟨trivial, trivial, trivial, trivial⟩

theorem a102967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102967 ⟨trivial, a102966, trivial⟩

theorem a102968 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102968 ⟨trivial, a102967, trivial⟩

theorem a102969 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2574.g102969 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102970 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2574.g102970 ⟨trivial, trivial, trivial⟩

theorem a102971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2574.g102971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102972 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102972 ⟨trivial, a102971, trivial⟩

theorem a102973 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102973 ⟨trivial, a102972, trivial⟩

theorem a102974 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102974 ⟨trivial, a102973, trivial⟩

theorem a102975 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2574.g102975 ⟨trivial, a102974, trivial, a102970, trivial⟩

theorem a102976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2574.g102976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102977 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102977 ⟨trivial, a102976, trivial⟩

theorem a102978 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102978 ⟨trivial, a102977, trivial⟩

theorem a102979 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102979 ⟨trivial, a102978, trivial⟩

theorem a102980 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2574.g102980 ⟨trivial, a102979, a102975, trivial, trivial⟩

theorem a102981 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2574.g102981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102982 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2574.g102982 ⟨a102981, a102980, a102969, a102968, trivial⟩

theorem a102983 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2574.g102983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102984 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2574.g102984 ⟨trivial, trivial, a102983, trivial⟩

theorem a102985 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2574.g102985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102986 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102986 ⟨trivial, a102985, trivial⟩

theorem a102987 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2574.g102987 ⟨trivial, a102986, a102984, trivial, trivial⟩

theorem a102988 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2574.g102988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102989 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2574.g102989 ⟨trivial, trivial, a102988, trivial⟩

theorem a102990 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2574.g102990 ⟨trivial, trivial, trivial, trivial⟩

theorem a102991 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102991 ⟨trivial, a102990, trivial⟩

theorem a102992 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102992 ⟨trivial, a102991, trivial⟩

theorem a102993 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2574.g102993 ⟨trivial, trivial, trivial⟩

theorem a102994 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2574.g102994 ⟨trivial, trivial, a102993, trivial⟩

theorem a102995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2574.g102995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102996 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102996 ⟨trivial, a102995, trivial⟩

theorem a102997 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102997 ⟨trivial, a102996, trivial⟩

theorem a102998 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2574.g102998 ⟨trivial, a102997, trivial⟩

theorem a102999 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2574.g102999 ⟨trivial, a102998, a102994, trivial, trivial⟩

theorem a103000 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2575.g103000 ⟨trivial, trivial, trivial, trivial⟩

theorem a103001 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2575.g103001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103002 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103002 ⟨trivial, a103001, trivial⟩

theorem a103003 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2575.g103003 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2575.g103004 ⟨a103003, a103002, a103000, trivial, trivial⟩

theorem a103005 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103005 ⟨trivial, a103004, trivial⟩

theorem a103006 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2575.g103006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103007 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2575.g103007 ⟨a103006, a103005, trivial⟩

theorem a103008 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103008 ⟨trivial, a103007, trivial⟩

theorem a103009 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2575.g103009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103010 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2575.g103010 ⟨a103009, a103008, a102999, trivial, a102992, trivial⟩

theorem a103011 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103011 ⟨trivial, a103010, trivial⟩

theorem a103012 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2575.g103012 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103013 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2575.g103013 ⟨a103012, trivial⟩

theorem a103014 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2575.g103014 ⟨a103013, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103015 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2575.g103015 ⟨a103014, a103011, a102989, a102987, trivial, trivial, trivial, trivial, a102982, trivial⟩

theorem a103016 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2575.g103016 ⟨a103015, a102965, a102794, a102776, a102771, a102770, trivial⟩

theorem a103017 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2575.g103017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103018 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2575.g103018 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103019 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2575.g103019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103020 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2575.g103020 ⟨trivial, trivial, trivial, trivial⟩

theorem a103021 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2575.g103021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103022 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2575.g103022 ⟨a103021, trivial, trivial, a103020, trivial⟩

theorem a103023 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2575.g103023 ⟨trivial, trivial, a103022, trivial⟩

theorem a103024 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2575.g103024 ⟨trivial, trivial, trivial, trivial⟩

theorem a103025 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2575.g103025 ⟨trivial, trivial, trivial, a103024, trivial⟩

theorem a103026 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103026 ⟨trivial, a103025, trivial⟩

theorem a103027 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2575.g103027 ⟨trivial, a103026, a103023, a103019, trivial⟩

theorem a103028 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2575.g103028 ⟨trivial, trivial, trivial⟩

theorem a103029 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103029 ⟨trivial, a103028, trivial⟩

theorem a103030 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103030 ⟨trivial, a103029, trivial⟩

theorem a103031 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2575.g103031 ⟨trivial, a103030, trivial, trivial⟩

theorem a103032 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2575.g103032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103033 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2575.g103033 ⟨a103032, a103031, trivial, trivial⟩

theorem a103034 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2575.g103034 ⟨trivial, trivial, trivial, trivial⟩

theorem a103035 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2575.g103035 ⟨trivial, a103034, trivial⟩

theorem a103036 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2575.g103036 ⟨trivial, a103035, trivial, trivial⟩

theorem a103037 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2575.g103037 ⟨trivial, trivial, trivial⟩

theorem a103038 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2575.g103038 ⟨trivial, trivial, trivial, trivial⟩

theorem a103039 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2575.g103039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
