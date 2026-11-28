module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1272
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1273
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1274
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1275
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0317

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a50880 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1272.g50880 ⟨trivial, a50879, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1272.g50881 ⟨a50880, a50874, trivial, trivial, trivial, trivial⟩

theorem a50882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1272.g50882 ⟨a50881, trivial, trivial⟩

theorem a50883 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1272.g50883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1272.g50884 ⟨a50883, trivial, trivial⟩

theorem a50885 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1272.g50885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50886 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50886 ⟨trivial, a50885, trivial⟩

theorem a50887 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1272.g50887 ⟨trivial, a50886, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50888 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1272.g50888 ⟨a50887, trivial, trivial, a50884, trivial⟩

theorem a50889 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1272.g50889 ⟨a50888, a50882, trivial⟩

theorem a50890 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1272.g50890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50891 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1272.g50891 ⟨a50890, trivial, trivial⟩

theorem a50892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1272.g50892 ⟨trivial, trivial, a50891, trivial⟩

theorem a50893 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1272.g50893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50894 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1272.g50894 ⟨a50893, trivial, trivial, trivial, trivial⟩

theorem a50895 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50895 ⟨trivial, a50894, trivial⟩

theorem a50896 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1272.g50896 ⟨trivial, a50895, trivial, trivial⟩

theorem a50897 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50897 ⟨trivial, a50896, trivial⟩

theorem a50898 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50898 ⟨trivial, a50897, trivial⟩

theorem a50899 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1272.g50899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50900 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1272.g50900 ⟨trivial, trivial, trivial, trivial⟩

theorem a50901 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50901 ⟨trivial, a50900, trivial⟩

theorem a50902 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1272.g50902 ⟨trivial, a50901, trivial, trivial, trivial, trivial, a50899, trivial⟩

theorem a50903 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1272.g50903 ⟨a50902, a50898, trivial, trivial, a50892, trivial⟩

theorem a50904 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1272.g50904 ⟨a50903, a50889, trivial⟩

theorem a50905 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1272.g50905 ⟨trivial, trivial, trivial⟩

theorem a50906 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50906 ⟨trivial, a50905, trivial⟩

theorem a50907 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1272.g50907 ⟨a50906, a50904, trivial⟩

theorem a50908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1272.g50908 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1272.g50909 ⟨a50908, trivial, trivial⟩

theorem a50910 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50910 ⟨trivial, a50909, trivial⟩

theorem a50911 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1272.g50911 ⟨trivial, trivial, trivial⟩

theorem a50912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50912 ⟨trivial, a50911, trivial⟩

theorem a50913 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1272.g50913 ⟨trivial, a50912, trivial, trivial, trivial, trivial⟩

theorem a50914 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1272.g50914 ⟨a50913, a50910, trivial⟩

theorem a50915 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1272.g50915 ⟨trivial, trivial, trivial⟩

theorem a50916 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1272.g50916 ⟨trivial, trivial, a50915, trivial⟩

theorem a50917 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1272.g50917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50918 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1272.g50918 ⟨trivial, a50917, trivial⟩

theorem a50919 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1272.g50919 ⟨trivial, a50918, trivial, trivial, trivial, trivial, trivial⟩

theorem a50920 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1273.g50920 ⟨a50919, trivial, trivial⟩

theorem a50921 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1273.g50921 ⟨trivial, trivial, trivial, trivial⟩

theorem a50922 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50922 ⟨trivial, a50921, trivial⟩

theorem a50923 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1273.g50923 ⟨trivial, a50922, trivial, trivial, trivial, trivial⟩

theorem a50924 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1273.g50924 ⟨a50923, a50920, trivial⟩

theorem a50925 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1273.g50925 ⟨trivial, trivial, trivial⟩

theorem a50926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1273.g50926 ⟨trivial, trivial, a50925, trivial, trivial, trivial, trivial, trivial⟩

theorem a50927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1273.g50927 ⟨a50926, trivial, trivial⟩

theorem a50928 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50928 ⟨trivial, a50927, trivial⟩

theorem a50929 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50929 ⟨trivial, a50928, trivial⟩

theorem a50930 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1273.g50930 ⟨trivial, trivial, trivial, trivial⟩

theorem a50931 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1273.g50931 ⟨trivial, trivial, a50930, trivial⟩

theorem a50932 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50932 ⟨trivial, a50931, trivial⟩

theorem a50933 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1273.g50933 ⟨trivial, a50932, trivial, trivial, trivial, trivial, trivial⟩

theorem a50934 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1273.g50934 ⟨a50933, a50929, a50924, trivial⟩

theorem a50935 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50935 ⟨trivial, a50934, trivial⟩

theorem a50936 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1273.g50936 ⟨trivial, trivial, trivial, trivial⟩

theorem a50937 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1273.g50937 ⟨trivial, trivial, trivial, trivial⟩

theorem a50938 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1273.g50938 ⟨trivial, trivial, trivial, trivial⟩

theorem a50939 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50939 ⟨trivial, a50938, trivial⟩

theorem a50940 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1273.g50940 ⟨trivial, a50939, a50937, trivial⟩

theorem a50941 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1273.g50941 ⟨a50940, trivial⟩

theorem a50942 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1273.g50942 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50943 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50943 ⟨trivial, a50942, trivial⟩

theorem a50944 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50944 ⟨trivial, a50943, trivial⟩

theorem a50945 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1273.g50945 ⟨trivial, a50944, trivial, trivial⟩

theorem a50946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50946 ⟨trivial, a50945, trivial⟩

theorem a50947 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1273.g50947 ⟨trivial, a50946, trivial, trivial⟩

theorem a50948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1273.g50948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50949 ⟨trivial, a50948, trivial⟩

theorem a50950 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50950 ⟨trivial, a50949, trivial⟩

theorem a50951 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1273.g50951 ⟨trivial, a50950, trivial, trivial⟩

theorem a50952 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1273.g50952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50953 ⟨trivial, a50952, trivial⟩

theorem a50954 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50954 ⟨trivial, a50953, trivial⟩

theorem a50955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1273.g50955 ⟨trivial, a50954, trivial, trivial⟩

theorem a50956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50956 ⟨trivial, a50955, trivial⟩

theorem a50957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1273.g50957 ⟨trivial, a50956, a50951, trivial⟩

theorem a50958 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1273.g50958 ⟨trivial, a50957, trivial⟩

theorem a50959 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1273.g50959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50960 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1274.g50960 ⟨a50959, a50958, trivial, a50947, trivial⟩

theorem a50961 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1274.g50961 ⟨a50960, trivial⟩

theorem a50962 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1274.g50962 ⟨trivial, a50961, a50941, trivial, trivial, trivial, a50936, trivial⟩

theorem a50963 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1274.g50963 ⟨a50962, a50935, a50916, trivial, a50914, trivial⟩

theorem a50964 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1274.g50964 ⟨a50963, a50907, trivial, trivial⟩

theorem a50965 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1274.g50965 ⟨a50964, a50864, trivial⟩

theorem a50966 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1274.g50966 ⟨trivial, trivial, trivial⟩

theorem a50967 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1274.g50967 ⟨trivial, trivial, trivial⟩

theorem a50968 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1274.g50968 ⟨trivial, trivial, trivial, trivial, a50967, trivial⟩

theorem a50969 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1274.g50969 ⟨a50968, a50966, trivial, trivial, trivial⟩

theorem a50970 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1274.g50970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1274.g50971 ⟨a50970, trivial, trivial, trivial, trivial⟩

theorem a50972 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1274.g50972 ⟨trivial, a50971, trivial⟩

theorem a50973 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1274.g50973 ⟨trivial, trivial, trivial⟩

theorem a50974 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1274.g50974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50975 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1274.g50975 ⟨a50974, a50973, trivial, trivial, trivial, trivial⟩

theorem a50976 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1274.g50976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50977 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1274.g50977 ⟨trivial, a50976, trivial⟩

theorem a50978 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1274.g50978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50979 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1274.g50979 ⟨trivial, trivial, trivial, trivial, trivial, a50978, trivial⟩

theorem a50980 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1274.g50980 ⟨a50979, a50977, trivial, trivial, trivial, a50975, trivial⟩

theorem a50981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1274.g50981 ⟨a50980, a50972, a50969, trivial⟩

theorem a50982 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1274.g50982 ⟨trivial, trivial, trivial⟩

theorem a50983 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1274.g50983 ⟨trivial, a50982, trivial⟩

theorem a50984 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1274.g50984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50985 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1274.g50985 ⟨a50984, a50983, trivial, trivial, trivial, trivial⟩

theorem a50986 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1274.g50986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1274.g50987 ⟨a50986, trivial, trivial, trivial, trivial, trivial⟩

theorem a50988 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1274.g50988 ⟨trivial, a50987, trivial⟩

theorem a50989 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1274.g50989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50990 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1274.g50990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a50989, trivial⟩

theorem a50991 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1274.g50991 ⟨a50990, a50988, trivial, a50985, trivial⟩

theorem a50992 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1274.g50992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50993 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1274.g50993 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50994 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1274.g50994 ⟨trivial, a50993, trivial⟩

theorem a50995 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1274.g50995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50996 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1274.g50996 ⟨a50995, a50994, trivial, a50992, trivial⟩

theorem a50997 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1274.g50997 ⟨trivial, a50996, trivial⟩

theorem a50998 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1274.g50998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50999 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1274.g50999 ⟨trivial, trivial, trivial⟩

theorem a51000 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1275.g51000 ⟨trivial, a50999, trivial, trivial, a50998, trivial⟩

theorem a51001 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1275.g51001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51002 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51002 ⟨trivial, a51001, trivial⟩

theorem a51003 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1275.g51003 ⟨trivial, a51002, trivial, trivial, trivial, trivial, a51000, trivial⟩

theorem a51004 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1275.g51004 ⟨a51003, a50997, trivial, trivial, trivial, a50991, trivial⟩

theorem a51005 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1275.g51005 ⟨a51004, trivial, a50981, trivial⟩

theorem a51006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1275.g51006 ⟨a51005, trivial⟩

theorem a51007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1275.g51007 ⟨trivial, trivial, trivial, trivial⟩

theorem a51008 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1275.g51008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51009 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1275.g51009 ⟨a51008, trivial, a51007, trivial⟩

theorem a51010 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1275.g51010 ⟨a51009, trivial⟩

theorem a51011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1275.g51011 ⟨a51010, a51006, trivial⟩

theorem a51012 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1275.g51012 ⟨trivial, trivial, trivial, trivial⟩

theorem a51013 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51013 ⟨trivial, a51012, trivial⟩

theorem a51014 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1275.g51014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51015 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1275.g51015 ⟨a51014, a51013, trivial, trivial, trivial, trivial⟩

theorem a51016 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1275.g51016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1275.g51017 ⟨a51016, trivial, trivial, trivial, trivial, trivial⟩

theorem a51018 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51018 ⟨trivial, a51017, trivial⟩

theorem a51019 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1275.g51019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51020 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1275.g51020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a51019, trivial⟩

theorem a51021 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1275.g51021 ⟨a51020, a51018, a51015, trivial⟩

theorem a51022 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1275.g51022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51023 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1275.g51023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51024 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51024 ⟨trivial, a51023, trivial⟩

theorem a51025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1275.g51025 ⟨trivial, a51024, trivial, a51022, trivial⟩

theorem a51026 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1275.g51026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51027 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51027 ⟨trivial, a51026, trivial⟩

theorem a51028 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1275.g51028 ⟨trivial, a51027, trivial, trivial, trivial, a51025, trivial⟩

theorem a51029 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1275.g51029 ⟨a51028, trivial, a51021, trivial⟩

theorem a51030 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1275.g51030 ⟨a51029, trivial⟩

theorem a51031 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1275.g51031 ⟨trivial, trivial, trivial, trivial⟩

theorem a51032 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51032 ⟨trivial, a51031, trivial⟩

theorem a51033 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1275.g51033 ⟨trivial, a51032, trivial, trivial, trivial, trivial⟩

theorem a51034 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1275.g51034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51035 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1275.g51035 ⟨trivial, a51034, trivial⟩

theorem a51036 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1275.g51036 ⟨trivial, a51035, a51033, trivial⟩

theorem a51037 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1275.g51037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51038 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1275.g51038 ⟨a51037, trivial, a51036, trivial⟩

theorem a51039 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1275.g51039 ⟨a51038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
