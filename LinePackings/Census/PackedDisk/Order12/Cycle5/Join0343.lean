module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1372
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1373
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1374
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1375
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0342

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a54880 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54880 ⟨a54879, trivial⟩

theorem a54881 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1372.g54881 ⟨trivial, trivial, trivial, trivial⟩

theorem a54882 : GoodAt (mkPar 12 5) tab12 [2, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54882 ⟨a54881, trivial⟩

theorem a54883 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1372.g54883 ⟨trivial, a54882, a54880, trivial, trivial⟩

theorem a54884 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1372.g54884 ⟨trivial, trivial, trivial⟩

theorem a54885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1372.g54885 ⟨trivial, trivial, trivial, trivial⟩

theorem a54886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1372.g54886 ⟨trivial, a54885, trivial⟩

theorem a54887 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1372.g54887 ⟨trivial, a54886, trivial⟩

theorem a54888 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1372.g54888 ⟨trivial, a54887, a54884, trivial⟩

theorem a54889 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1372.g54889 ⟨trivial, a54888, trivial⟩

theorem a54890 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1372.g54890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54891 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 10 Block1372.g54891 ⟨a54890, a54889, trivial, a54883, trivial, a54878, trivial⟩

theorem a54892 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1372.g54892 ⟨a54891, a54877, a54857, trivial, trivial⟩

theorem a54893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1372.g54893 ⟨a54892, a54854, trivial⟩

theorem a54894 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1372.g54894 ⟨trivial, trivial, trivial⟩

theorem a54895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54895 ⟨a54894, trivial⟩

theorem a54896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1372.g54896 ⟨trivial, a54895, trivial⟩

theorem a54897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1372.g54897 ⟨trivial, a54896, trivial, trivial⟩

theorem a54898 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54898 ⟨a54897, trivial⟩

theorem a54899 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1372.g54899 ⟨trivial, a54898, trivial⟩

theorem a54900 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1372.g54900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54901 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1372.g54901 ⟨a54900, a54899, trivial⟩

theorem a54902 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1372.g54902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54903 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1372.g54903 ⟨a54902, trivial, trivial, trivial, trivial, trivial⟩

theorem a54904 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1372.g54904 ⟨a54903, a54901, trivial⟩

theorem a54905 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1372.g54905 ⟨trivial, trivial, trivial, trivial⟩

theorem a54906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1372.g54906 ⟨a54905, trivial, a54904, trivial⟩

theorem a54907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1372.g54907 ⟨trivial, trivial, trivial⟩

theorem a54908 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1372.g54908 ⟨trivial, trivial, trivial⟩

theorem a54909 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54909 ⟨a54908, trivial⟩

theorem a54910 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1372.g54910 ⟨trivial, trivial, trivial⟩

theorem a54911 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54911 ⟨a54910, trivial⟩

theorem a54912 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1372.g54912 ⟨trivial, a54911, a54909, trivial⟩

theorem a54913 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1372.g54913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1372.g54914 ⟨a54913, trivial, trivial, trivial, trivial⟩

theorem a54915 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1372.g54915 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54916 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1372.g54916 ⟨trivial, trivial, trivial, trivial, trivial, a54915, trivial⟩

theorem a54917 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1372.g54917 ⟨a54916, trivial, a54914, trivial⟩

theorem a54918 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1372.g54918 ⟨a54917, trivial⟩

theorem a54919 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1372.g54919 ⟨trivial, a54918, trivial⟩

theorem a54920 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1373.g54920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54921 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1373.g54921 ⟨trivial, trivial, a54920, trivial⟩

theorem a54922 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1373.g54922 ⟨a54921, trivial⟩

theorem a54923 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1373.g54923 ⟨trivial, a54922, trivial, trivial, trivial, trivial⟩

theorem a54924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1373.g54924 ⟨a54923, a54919, a54912, trivial, trivial⟩

theorem a54925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1373.g54925 ⟨a54924, a54907, trivial⟩

theorem a54926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1373.g54926 ⟨trivial, trivial, trivial⟩

theorem a54927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1373.g54927 ⟨trivial, a54926, trivial, trivial⟩

theorem a54928 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1373.g54928 ⟨trivial, trivial, a54927, trivial⟩

theorem a54929 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1373.g54929 ⟨trivial, a54928, trivial⟩

theorem a54930 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1373.g54930 ⟨trivial, trivial, trivial, trivial⟩

theorem a54931 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1373.g54931 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54932 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1373.g54932 ⟨a54931, trivial⟩

theorem a54933 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1373.g54933 ⟨trivial, a54932, trivial, trivial⟩

theorem a54934 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1373.g54934 ⟨trivial, a54933, a54930, trivial, trivial, trivial, trivial⟩

theorem a54935 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1373.g54935 ⟨a54934, a54929, trivial, trivial⟩

theorem a54936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1373.g54936 ⟨a54935, a54925, trivial⟩

theorem a54937 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1373.g54937 ⟨trivial, trivial, trivial⟩

theorem a54938 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1373.g54938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54939 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1373.g54939 ⟨a54938, a54937, trivial, trivial⟩

theorem a54940 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1373.g54940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1373.g54941 ⟨a54940, a54939, trivial⟩

theorem a54942 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1373.g54942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54943 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1373.g54943 ⟨a54942, trivial, trivial, trivial⟩

theorem a54944 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1373.g54944 ⟨trivial, a54943, trivial⟩

theorem a54945 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1373.g54945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54946 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1373.g54946 ⟨a54945, a54944, trivial, trivial, trivial⟩

theorem a54947 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1373.g54947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54948 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1373.g54948 ⟨a54947, a54946, trivial⟩

theorem a54949 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1373.g54949 ⟨trivial, a54948, trivial⟩

theorem a54950 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1373.g54950 ⟨trivial, a54949, trivial, trivial⟩

theorem a54951 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1373.g54951 ⟨trivial, trivial, trivial, trivial⟩

theorem a54952 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1373.g54952 ⟨trivial, trivial, trivial, trivial⟩

theorem a54953 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1373.g54953 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1373.g54954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54955 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1373.g54955 ⟨trivial, a54954, trivial⟩

theorem a54956 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1373.g54956 ⟨trivial, a54955, a54953, trivial⟩

theorem a54957 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1373.g54957 ⟨trivial, a54956, trivial⟩

theorem a54958 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1373.g54958 ⟨trivial, a54957, trivial, trivial⟩

theorem a54959 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1373.g54959 ⟨trivial, trivial, trivial⟩

theorem a54960 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54960 ⟨trivial, a54959, trivial⟩

theorem a54961 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1374.g54961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54962 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1374.g54962 ⟨a54961, a54960, a54958, a54952, trivial, trivial, a54951, trivial⟩

theorem a54963 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1374.g54963 ⟨a54962, a54950, trivial, trivial, a54941, trivial⟩

theorem a54964 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1374.g54964 ⟨a54963, a54936, trivial⟩

theorem a54965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1374.g54965 ⟨trivial, trivial, trivial, trivial⟩

theorem a54966 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54966 ⟨trivial, a54965, trivial⟩

theorem a54967 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1374.g54967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54968 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1374.g54968 ⟨a54967, a54966, trivial, trivial⟩

theorem a54969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1374.g54969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1374.g54970 ⟨a54969, a54968, trivial⟩

theorem a54971 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1374.g54971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54972 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1374.g54972 ⟨a54971, trivial, trivial, trivial⟩

theorem a54973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1374.g54973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1374.g54974 ⟨a54973, a54972, trivial⟩

theorem a54975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54975 ⟨trivial, a54974, trivial⟩

theorem a54976 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1374.g54976 ⟨trivial, trivial, trivial, trivial⟩

theorem a54977 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1374.g54977 ⟨trivial, trivial, a54976, trivial⟩

theorem a54978 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1374.g54978 ⟨trivial, trivial, trivial, trivial⟩

theorem a54979 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54979 ⟨trivial, a54978, trivial⟩

theorem a54980 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1374.g54980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54981 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1374.g54981 ⟨a54980, a54979, trivial, trivial, trivial, trivial, a54977, trivial⟩

theorem a54982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1374.g54982 ⟨a54981, a54975, a54970, trivial⟩

theorem a54983 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1374.g54983 ⟨trivial, trivial, trivial⟩

theorem a54984 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54984 ⟨trivial, a54983, trivial⟩

theorem a54985 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1374.g54985 ⟨trivial, a54984, trivial, trivial⟩

theorem a54986 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1374.g54986 ⟨trivial, trivial, trivial, trivial⟩

theorem a54987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1374.g54987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54988 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1374.g54988 ⟨a54987, a54986, trivial⟩

theorem a54989 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1374.g54989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54990 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1374.g54990 ⟨a54989, trivial, trivial, trivial⟩

theorem a54991 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1374.g54991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54992 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1374.g54992 ⟨a54991, a54990, trivial⟩

theorem a54993 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54993 ⟨trivial, a54992, trivial⟩

theorem a54994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1374.g54994 ⟨trivial, trivial, trivial, trivial⟩

theorem a54995 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1374.g54995 ⟨trivial, trivial, trivial, trivial⟩

theorem a54996 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54996 ⟨trivial, a54995, trivial⟩

theorem a54997 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1374.g54997 ⟨trivial, a54996, trivial, trivial, trivial, a54994, trivial⟩

theorem a54998 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1374.g54998 ⟨a54997, a54993, a54988, trivial⟩

theorem a54999 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1374.g54999 ⟨trivial, a54998, trivial⟩

theorem a55000 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1375.g55000 ⟨trivial, a54999, a54985, trivial⟩

theorem a55001 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1375.g55001 ⟨trivial, trivial, trivial⟩

theorem a55002 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55002 ⟨trivial, trivial, trivial, trivial⟩

theorem a55003 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55003 ⟨trivial, a55002, trivial⟩

theorem a55004 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1375.g55004 ⟨trivial, a55003, trivial, trivial, trivial, trivial, trivial⟩

theorem a55005 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1375.g55005 ⟨a55004, a55001, trivial, trivial⟩

theorem a55006 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55006 ⟨trivial, a55005, trivial⟩

theorem a55007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55007 ⟨trivial, trivial, trivial, trivial⟩

theorem a55008 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1375.g55008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55009 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55009 ⟨trivial, a55008, trivial⟩

theorem a55010 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55010 ⟨trivial, a55009, trivial⟩

theorem a55011 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1375.g55011 ⟨trivial, a55010, trivial, trivial, trivial, a55007, trivial⟩

theorem a55012 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1375.g55012 ⟨a55011, a55006, trivial⟩

theorem a55013 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55013 ⟨trivial, a55012, trivial⟩

theorem a55014 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55014 ⟨trivial, trivial, trivial, trivial⟩

theorem a55015 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55015 ⟨trivial, trivial, trivial, trivial⟩

theorem a55016 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55016 ⟨trivial, a55015, trivial⟩

theorem a55017 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1375.g55017 ⟨trivial, a55016, trivial, a55014, trivial⟩

theorem a55018 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55018 ⟨trivial, trivial, trivial, trivial⟩

theorem a55019 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1375.g55019 ⟨trivial, trivial, a55018, trivial⟩

theorem a55020 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55020 ⟨trivial, trivial, trivial, trivial⟩

theorem a55021 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1375.g55021 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1375.g55022 ⟨trivial, trivial, a55021, trivial⟩

theorem a55023 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55023 ⟨trivial, a55022, trivial⟩

theorem a55024 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1375.g55024 ⟨trivial, a55023, trivial, a55020, trivial⟩

theorem a55025 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55025 ⟨trivial, a55024, trivial⟩

theorem a55026 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1375.g55026 ⟨trivial, a55025, trivial, trivial⟩

theorem a55027 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1375.g55027 ⟨trivial, trivial, trivial, trivial⟩

theorem a55028 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55028 ⟨trivial, a55027, trivial⟩

theorem a55029 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1375.g55029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55030 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1375.g55030 ⟨a55029, a55028, a55026, a55019, trivial, trivial, trivial, a55017, trivial⟩

theorem a55031 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1375.g55031 ⟨a55030, a55013, a55000, trivial, trivial, a54982, trivial⟩

theorem a55032 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1375.g55032 ⟨a55031, a54964, trivial⟩

theorem a55033 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1375.g55033 ⟨trivial, trivial, trivial⟩

theorem a55034 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55034 ⟨trivial, a55033, trivial⟩

theorem a55035 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1375.g55035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55036 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1375.g55036 ⟨a55035, a55034, trivial⟩

theorem a55037 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1375.g55037 ⟨trivial, a55036, trivial⟩

theorem a55038 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1375.g55038 ⟨a55037, a55032, trivial⟩

theorem a55039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1375.g55039 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
