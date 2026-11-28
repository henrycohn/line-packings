module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2172
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2173
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2174
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2175
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0542

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a86880 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2172.g86880 ⟨trivial, a86879, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86881 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2172.g86881 ⟨a86880, trivial, trivial⟩

theorem a86882 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2172.g86882 ⟨trivial, trivial, trivial, trivial⟩

theorem a86883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2172.g86883 ⟨trivial, trivial, a86882, trivial⟩

theorem a86884 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2172.g86884 ⟨trivial, a86883, trivial⟩

theorem a86885 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2172.g86885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86886 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2172.g86886 ⟨a86885, a86884, trivial, trivial, trivial⟩

theorem a86887 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2172.g86887 ⟨a86886, trivial⟩

theorem a86888 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2172.g86888 ⟨trivial, trivial, trivial, trivial⟩

theorem a86889 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2172.g86889 ⟨trivial, a86888, trivial⟩

theorem a86890 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2172.g86890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86891 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2172.g86891 ⟨a86890, a86889, trivial, trivial, trivial⟩

theorem a86892 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2172.g86892 ⟨a86891, trivial⟩

theorem a86893 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2172.g86893 ⟨trivial, a86892, a86887, trivial⟩

theorem a86894 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2172.g86894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86895 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2172.g86895 ⟨a86894, trivial, trivial⟩

theorem a86896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2172.g86896 ⟨trivial, a86895, trivial⟩

theorem a86897 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2172.g86897 ⟨trivial, a86896, trivial⟩

theorem a86898 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2172.g86898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86899 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2172.g86899 ⟨a86898, a86897, trivial, trivial⟩

theorem a86900 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2172.g86900 ⟨trivial, trivial, trivial, trivial⟩

theorem a86901 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2172.g86901 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86902 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2172.g86902 ⟨trivial, trivial, a86901, trivial⟩

theorem a86903 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2172.g86903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86902, trivial⟩

theorem a86904 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2172.g86904 ⟨a86903, a86900, trivial, trivial, trivial⟩

theorem a86905 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2172.g86905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86906 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2172.g86906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86905, trivial⟩

theorem a86907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2172.g86907 ⟨a86906, trivial, a86904, trivial⟩

theorem a86908 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2172.g86908 ⟨trivial, a86907, trivial⟩

theorem a86909 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2172.g86909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86910 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2172.g86910 ⟨trivial, trivial, trivial, a86909, trivial⟩

theorem a86911 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2172.g86911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86912 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2172.g86912 ⟨trivial, trivial, trivial, a86911, trivial⟩

theorem a86913 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2172.g86913 ⟨trivial, a86912, trivial⟩

theorem a86914 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2172.g86914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86915 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2172.g86915 ⟨a86914, a86913, trivial, trivial, trivial, trivial, trivial, a86910, trivial⟩

theorem a86916 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2172.g86916 ⟨a86915, a86908, trivial, trivial, trivial⟩

theorem a86917 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2172.g86917 ⟨a86916, trivial⟩

theorem a86918 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2172.g86918 ⟨trivial, a86917, a86899, trivial⟩

theorem a86919 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2172.g86919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86920 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2173.g86920 ⟨a86919, trivial, trivial, trivial⟩

theorem a86921 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86921 ⟨trivial, a86920, trivial⟩

theorem a86922 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86922 ⟨trivial, a86921, trivial⟩

theorem a86923 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2173.g86923 ⟨trivial, a86922, trivial, trivial⟩

theorem a86924 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2173.g86924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2173.g86925 ⟨trivial, trivial, a86924, trivial⟩

theorem a86926 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86926 ⟨trivial, a86925, trivial⟩

theorem a86927 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2173.g86927 ⟨trivial, a86926, trivial, trivial, trivial⟩

theorem a86928 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2173.g86928 ⟨a86927, trivial⟩

theorem a86929 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2173.g86929 ⟨trivial, a86928, trivial, trivial, trivial, a86923, trivial⟩

theorem a86930 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2173.g86930 ⟨a86929, a86918, a86893, trivial, a86881, trivial⟩

theorem a86931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2173.g86931 ⟨a86930, trivial, trivial⟩

theorem a86932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2173.g86932 ⟨a86931, a86874, trivial⟩

theorem a86933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2173.g86933 ⟨trivial, trivial, trivial⟩

theorem a86934 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2173.g86934 ⟨trivial, trivial, trivial⟩

theorem a86935 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2173.g86935 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86936 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2173.g86936 ⟨trivial, trivial, a86935, trivial⟩

theorem a86937 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86937 ⟨trivial, a86936, trivial⟩

theorem a86938 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2173.g86938 ⟨trivial, a86937, trivial, trivial, trivial⟩

theorem a86939 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86939 ⟨trivial, a86938, trivial⟩

theorem a86940 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86940 ⟨trivial, a86939, trivial⟩

theorem a86941 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2173.g86941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86942 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 63 Block2173.g86942 ⟨a86941, a86940, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2173.g86943 ⟨a86942, a86934, trivial, trivial, trivial, a86933, trivial⟩

theorem a86944 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2173.g86944 ⟨a86943, trivial, trivial⟩

theorem a86945 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2173.g86945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86946 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2173.g86946 ⟨a86945, trivial, trivial, trivial⟩

theorem a86947 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2173.g86947 ⟨trivial, trivial, trivial⟩

theorem a86948 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86948 ⟨trivial, a86947, trivial⟩

theorem a86949 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2173.g86949 ⟨trivial, a86948, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86950 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2173.g86950 ⟨a86949, trivial, trivial⟩

theorem a86951 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86951 ⟨trivial, a86950, trivial⟩

theorem a86952 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2173.g86952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86953 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2173.g86953 ⟨a86952, a86951, trivial, trivial, a86946, trivial⟩

theorem a86954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2173.g86954 ⟨a86953, a86944, trivial⟩

theorem a86955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2173.g86955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86956 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2173.g86956 ⟨a86955, trivial, trivial⟩

theorem a86957 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2173.g86957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2173.g86958 ⟨a86957, trivial, trivial⟩

theorem a86959 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2173.g86959 ⟨trivial, a86958, trivial⟩

theorem a86960 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2174.g86960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86961 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2174.g86961 ⟨a86960, a86959, a86956, trivial⟩

theorem a86962 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2174.g86962 ⟨trivial, trivial, trivial, trivial⟩

theorem a86963 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2174.g86963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86964 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2174.g86964 ⟨a86963, trivial, trivial, trivial⟩

theorem a86965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2174.g86965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86966 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2174.g86966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86965, trivial⟩

theorem a86967 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2174.g86967 ⟨a86966, a86964, trivial⟩

theorem a86968 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86968 ⟨trivial, a86967, trivial⟩

theorem a86969 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2174.g86969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2174.g86970 ⟨a86969, a86968, trivial, trivial, trivial⟩

theorem a86971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2174.g86971 ⟨trivial, trivial, trivial, trivial⟩

theorem a86972 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2174.g86972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86973 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2174.g86973 ⟨a86972, a86971, trivial⟩

theorem a86974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86974 ⟨trivial, a86973, trivial⟩

theorem a86975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86975 ⟨trivial, a86974, trivial⟩

theorem a86976 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2174.g86976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86977 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2174.g86977 ⟨a86976, trivial, trivial, trivial⟩

theorem a86978 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2174.g86978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86979 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2174.g86979 ⟨a86978, a86977, trivial⟩

theorem a86980 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86980 ⟨trivial, a86979, trivial⟩

theorem a86981 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2174.g86981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2174.g86982 ⟨a86981, a86980, a86975, trivial, trivial⟩

theorem a86983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86983 ⟨trivial, a86982, trivial⟩

theorem a86984 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2174.g86984 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86985 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2174.g86985 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86986 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86986 ⟨trivial, a86985, trivial⟩

theorem a86987 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2174.g86987 ⟨trivial, a86986, trivial, trivial, trivial, a86984, trivial⟩

theorem a86988 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2174.g86988 ⟨a86987, a86983, a86970, trivial⟩

theorem a86989 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86989 ⟨trivial, a86988, trivial⟩

theorem a86990 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2174.g86990 ⟨trivial, trivial, trivial, trivial⟩

theorem a86991 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2174.g86991 ⟨a86990, a86989, a86962, trivial⟩

theorem a86992 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2174.g86992 ⟨trivial, trivial, trivial, trivial⟩

theorem a86993 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2174.g86993 ⟨trivial, trivial, trivial, trivial, trivial, a86992, trivial⟩

theorem a86994 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2174.g86994 ⟨a86993, trivial, trivial, trivial⟩

theorem a86995 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2174.g86995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86996 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2174.g86996 ⟨a86995, a86994, trivial⟩

theorem a86997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86997 ⟨trivial, a86996, trivial⟩

theorem a86998 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2174.g86998 ⟨trivial, trivial, trivial, trivial⟩

theorem a86999 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2174.g86999 ⟨trivial, a86998, trivial⟩

theorem a87000 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2175.g87000 ⟨trivial, a86999, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87001 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2175.g87001 ⟨a87000, a86997, trivial, trivial⟩

theorem a87002 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2175.g87002 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87003 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2175.g87003 ⟨a87002, a87001, trivial⟩

theorem a87004 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87004 ⟨trivial, a87003, trivial⟩

theorem a87005 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2175.g87005 ⟨trivial, trivial, trivial, trivial⟩

theorem a87006 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2175.g87006 ⟨trivial, trivial, trivial, trivial⟩

theorem a87007 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87007 ⟨trivial, a87006, trivial⟩

theorem a87008 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2175.g87008 ⟨trivial, a87007, trivial, a87005, trivial⟩

theorem a87009 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2175.g87009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87010 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2175.g87010 ⟨a87009, trivial⟩

theorem a87011 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2175.g87011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87012 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2175.g87012 ⟨a87011, trivial⟩

theorem a87013 : GoodAt (mkPar 12 5) tab12 [3, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2175.g87013 ⟨trivial, a87012, a87010, trivial⟩

theorem a87014 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2175.g87014 ⟨trivial, trivial, trivial, trivial⟩

theorem a87015 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87015 ⟨trivial, a87014, trivial⟩

theorem a87016 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2175.g87016 ⟨trivial, a87015, trivial, trivial, trivial, trivial⟩

theorem a87017 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2175.g87017 ⟨trivial, trivial, trivial, trivial⟩

theorem a87018 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2175.g87018 ⟨trivial, trivial, trivial, trivial⟩

theorem a87019 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87019 ⟨trivial, a87018, trivial⟩

theorem a87020 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2175.g87020 ⟨trivial, a87019, a87017, trivial, trivial, trivial⟩

theorem a87021 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87021 ⟨trivial, a87020, trivial⟩

theorem a87022 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2175.g87022 ⟨trivial, a87021, trivial, a87016, trivial⟩

theorem a87023 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2175.g87023 ⟨a87022, trivial⟩

theorem a87024 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2175.g87024 ⟨trivial, a87023, trivial, trivial⟩

theorem a87025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2175.g87025 ⟨trivial, trivial, trivial⟩

theorem a87026 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87026 ⟨trivial, a87025, trivial⟩

theorem a87027 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2175.g87027 ⟨trivial, a87026, trivial, trivial, trivial⟩

theorem a87028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2175.g87028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87029 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87029 ⟨trivial, a87028, trivial⟩

theorem a87030 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2175.g87030 ⟨trivial, a87029, a87027, trivial⟩

theorem a87031 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2175.g87031 ⟨trivial, a87030, trivial⟩

theorem a87032 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2175.g87032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87033 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2175.g87033 ⟨a87032, a87031, a87024, a87013, trivial, trivial, a87008, trivial⟩

theorem a87034 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2175.g87034 ⟨a87033, a87004, a86991, trivial, trivial, a86961, trivial⟩

theorem a87035 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2175.g87035 ⟨a87034, trivial, trivial, a86954, trivial⟩

theorem a87036 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2175.g87036 ⟨a87035, a86932, trivial⟩

theorem a87037 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2175.g87037 ⟨trivial, trivial, trivial, trivial⟩

theorem a87038 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2175.g87038 ⟨a87037, trivial⟩

theorem a87039 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2175.g87039 ⟨trivial, a87038, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
