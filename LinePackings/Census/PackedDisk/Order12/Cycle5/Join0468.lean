module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1872
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1873
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1874
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1875
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0467

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a74880 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1872.g74880 ⟨a74879, a74874, trivial, trivial, a74870, trivial⟩

theorem a74881 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1872.g74881 ⟨a74880, a74866, trivial⟩

theorem a74882 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74882 ⟨trivial, a74881, trivial⟩

theorem a74883 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1872.g74883 ⟨trivial, trivial, trivial, trivial⟩

theorem a74884 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1872.g74884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74885 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1872.g74885 ⟨trivial, trivial, a74884, trivial⟩

theorem a74886 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74886 ⟨trivial, a74885, trivial⟩

theorem a74887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1872.g74887 ⟨trivial, a74886, a74883, trivial, trivial⟩

theorem a74888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1872.g74888 ⟨a74887, trivial, trivial⟩

theorem a74889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1872.g74889 ⟨trivial, trivial, trivial⟩

theorem a74890 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74890 ⟨trivial, a74889, trivial⟩

theorem a74891 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1872.g74891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74892 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1872.g74892 ⟨a74891, a74890, a74888, trivial⟩

theorem a74893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1872.g74893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74894 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1872.g74894 ⟨a74893, trivial, trivial⟩

theorem a74895 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1872.g74895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1872.g74896 ⟨a74895, trivial, a74894, trivial⟩

theorem a74897 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74897 ⟨trivial, a74896, trivial⟩

theorem a74898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1872.g74898 ⟨trivial, trivial, trivial, trivial⟩

theorem a74899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74899 ⟨trivial, a74898, trivial⟩

theorem a74900 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1872.g74900 ⟨trivial, a74899, trivial, trivial⟩

theorem a74901 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1872.g74901 ⟨trivial, trivial, trivial, a74900, trivial⟩

theorem a74902 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74902 ⟨trivial, a74901, trivial⟩

theorem a74903 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1872.g74903 ⟨trivial, a74902, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74904 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1872.g74904 ⟨a74903, a74897, trivial, a74892, trivial⟩

theorem a74905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1872.g74905 ⟨trivial, trivial, trivial, trivial⟩

theorem a74906 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74906 ⟨trivial, a74905, trivial⟩

theorem a74907 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1872.g74907 ⟨trivial, trivial, trivial, trivial⟩

theorem a74908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74908 ⟨trivial, a74907, trivial⟩

theorem a74909 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1872.g74909 ⟨trivial, a74908, trivial, trivial⟩

theorem a74910 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1872.g74910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74911 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1872.g74911 ⟨a74910, a74909, trivial⟩

theorem a74912 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74912 ⟨trivial, a74911, trivial⟩

theorem a74913 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1872.g74913 ⟨trivial, a74912, trivial, a74906, trivial⟩

theorem a74914 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1872.g74914 ⟨trivial, trivial, trivial⟩

theorem a74915 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1872.g74915 ⟨trivial, a74914, trivial⟩

theorem a74916 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1872.g74916 ⟨trivial, a74915, trivial, a74913, trivial⟩

theorem a74917 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1872.g74917 ⟨trivial, trivial, trivial, trivial⟩

theorem a74918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1872.g74918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1872.g74919 ⟨a74918, trivial, trivial⟩

theorem a74920 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74920 ⟨trivial, a74919, trivial⟩

theorem a74921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1873.g74921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74922 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1873.g74922 ⟨a74921, trivial, trivial⟩

theorem a74923 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74923 ⟨trivial, a74922, trivial⟩

theorem a74924 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74924 ⟨trivial, a74923, trivial⟩

theorem a74925 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1873.g74925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74926 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1873.g74926 ⟨a74925, a74924, a74920, trivial⟩

theorem a74927 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74927 ⟨trivial, a74926, trivial⟩

theorem a74928 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1873.g74928 ⟨trivial, a74927, trivial, a74917, trivial⟩

theorem a74929 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1873.g74929 ⟨trivial, trivial, trivial, trivial⟩

theorem a74930 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74930 ⟨trivial, a74929, trivial⟩

theorem a74931 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1873.g74931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74932 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1873.g74932 ⟨a74931, a74930, trivial, trivial, trivial⟩

theorem a74933 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1873.g74933 ⟨a74932, trivial, trivial⟩

theorem a74934 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1873.g74934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74935 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1873.g74935 ⟨a74934, a74933, trivial⟩

theorem a74936 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1873.g74936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74937 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1873.g74937 ⟨a74936, trivial, trivial⟩

theorem a74938 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1873.g74938 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1873.g74939 ⟨a74938, a74937, trivial⟩

theorem a74940 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74940 ⟨trivial, a74939, trivial⟩

theorem a74941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1873.g74941 ⟨trivial, trivial, trivial, trivial⟩

theorem a74942 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74942 ⟨trivial, a74941, trivial⟩

theorem a74943 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1873.g74943 ⟨trivial, a74942, trivial, trivial⟩

theorem a74944 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1873.g74944 ⟨trivial, trivial, a74943, trivial⟩

theorem a74945 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74945 ⟨trivial, a74944, trivial⟩

theorem a74946 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1873.g74946 ⟨trivial, a74945, trivial, trivial, trivial, trivial, trivial⟩

theorem a74947 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1873.g74947 ⟨a74946, a74940, a74935, trivial⟩

theorem a74948 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74948 ⟨trivial, a74947, trivial⟩

theorem a74949 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1873.g74949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74950 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1873.g74950 ⟨trivial, trivial, trivial, trivial, a74949, trivial⟩

theorem a74951 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1873.g74951 ⟨trivial, trivial, trivial, trivial⟩

theorem a74952 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1873.g74952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1873.g74953 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74954 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1873.g74954 ⟨trivial, a74953, trivial⟩

theorem a74955 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1873.g74955 ⟨trivial, a74954, a74952, trivial⟩

theorem a74956 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1873.g74956 ⟨a74955, trivial⟩

theorem a74957 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1873.g74957 ⟨trivial, a74956, trivial, a74951, trivial⟩

theorem a74958 : GoodAt (mkPar 12 5) tab12 [5, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1873.g74958 ⟨trivial, trivial, trivial, a74957, trivial⟩

theorem a74959 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1873.g74959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 6, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1874.g74960 ⟨trivial, trivial, trivial, trivial⟩

theorem a74961 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74961 ⟨trivial, a74960, trivial⟩

theorem a74962 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1874.g74962 ⟨trivial, a74961, trivial, trivial, trivial⟩

theorem a74963 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74963 ⟨trivial, a74962, trivial⟩

theorem a74964 : GoodAt (mkPar 12 5) tab12 [6, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1874.g74964 ⟨trivial, a74963, trivial, a74959, trivial⟩

theorem a74965 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1874.g74965 ⟨trivial, trivial, trivial, trivial⟩

theorem a74966 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74966 ⟨trivial, a74965, trivial⟩

theorem a74967 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1874.g74967 ⟨trivial, a74966, trivial, trivial, trivial⟩

theorem a74968 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74968 ⟨trivial, a74967, trivial⟩

theorem a74969 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1874.g74969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74970 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block1874.g74970 ⟨a74969, a74968, trivial, a74964, a74958, trivial, trivial, trivial, trivial, a74950, trivial⟩

theorem a74971 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block1874.g74971 ⟨a74970, a74948, trivial, a74928, a74916, trivial, trivial, trivial, a74904, trivial⟩

theorem a74972 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1874.g74972 ⟨a74971, a74882, a74844, trivial, trivial, a74817, trivial⟩

theorem a74973 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1874.g74973 ⟨a74972, a74772, trivial⟩

theorem a74974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1874.g74974 ⟨trivial, trivial, trivial⟩

theorem a74975 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1874.g74975 ⟨a74974, trivial⟩

theorem a74976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74976 ⟨trivial, a74975, trivial⟩

theorem a74977 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1874.g74977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1874.g74978 ⟨a74977, trivial, trivial, trivial, trivial⟩

theorem a74979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1874.g74979 ⟨a74978, a74976, trivial⟩

theorem a74980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1874.g74980 ⟨trivial, trivial, trivial, trivial⟩

theorem a74981 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1874.g74981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74982 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1874.g74982 ⟨trivial, trivial, trivial⟩

theorem a74983 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74983 ⟨trivial, a74982, trivial⟩

theorem a74984 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1874.g74984 ⟨a74983, trivial⟩

theorem a74985 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1874.g74985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74986 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1874.g74986 ⟨a74985, a74984, a74981, trivial, trivial, a74980, trivial⟩

theorem a74987 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1874.g74987 ⟨a74986, a74979, trivial⟩

theorem a74988 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74988 ⟨trivial, a74987, trivial⟩

theorem a74989 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1874.g74989 ⟨a74988, a74973, trivial⟩

theorem a74990 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1874.g74990 ⟨trivial, trivial, trivial, trivial⟩

theorem a74991 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74991 ⟨trivial, a74990, trivial⟩

theorem a74992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1874.g74992 ⟨a74991, trivial⟩

theorem a74993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1874.g74993 ⟨trivial, a74992, trivial⟩

theorem a74994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1874.g74994 ⟨trivial, trivial, trivial, trivial⟩

theorem a74995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1874.g74995 ⟨a74994, a74993, trivial⟩

theorem a74996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1874.g74996 ⟨a74995, trivial⟩

theorem a74997 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1874.g74997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74998 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1874.g74998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74999 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block1874.g74999 ⟨a74998, trivial, a74997, trivial, trivial, trivial⟩

theorem a75000 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1875.g75000 ⟨a74999, trivial, trivial⟩

theorem a75001 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1875.g75001 ⟨a75000, a74996, trivial⟩

theorem a75002 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1875.g75002 ⟨trivial, trivial, trivial⟩

theorem a75003 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75003 ⟨trivial, a75002, trivial⟩

theorem a75004 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1875.g75004 ⟨trivial, trivial, trivial⟩

theorem a75005 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75005 ⟨trivial, a75004, trivial⟩

theorem a75006 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75006 ⟨trivial, a75005, trivial⟩

theorem a75007 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1875.g75007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75008 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 247 Block1875.g75008 ⟨trivial, trivial, trivial, trivial, a75007, trivial, trivial, trivial, trivial⟩

theorem a75009 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1875.g75009 ⟨a75008, a75006, trivial, trivial, a75003, trivial⟩

theorem a75010 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1875.g75010 ⟨a75009, a75001, trivial⟩

theorem a75011 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1875.g75011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75012 ⟨trivial, a75011, trivial⟩

theorem a75013 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75013 ⟨trivial, a75012, trivial⟩

theorem a75014 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75014 ⟨trivial, a75013, trivial⟩

theorem a75015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75015 ⟨trivial, a75014, trivial⟩

theorem a75016 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1875.g75016 ⟨a75015, trivial⟩

theorem a75017 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1875.g75017 ⟨a75016, trivial, trivial⟩

theorem a75018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1875.g75018 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75019 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75019 ⟨trivial, a75018, trivial⟩

theorem a75020 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75020 ⟨trivial, a75019, trivial⟩

theorem a75021 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75021 ⟨trivial, a75020, trivial⟩

theorem a75022 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1875.g75022 ⟨a75021, trivial⟩

theorem a75023 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1875.g75023 ⟨a75022, trivial, trivial, trivial⟩

theorem a75024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1875.g75024 ⟨a75023, a75017, trivial⟩

theorem a75025 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1875.g75025 ⟨trivial, trivial, trivial, trivial⟩

theorem a75026 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1875.g75026 ⟨a75025, trivial⟩

theorem a75027 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1875.g75027 ⟨a75026, trivial, trivial, trivial, trivial⟩

theorem a75028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1875.g75028 ⟨a75027, trivial, trivial, trivial⟩

theorem a75029 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1875.g75029 ⟨a75028, a75024, trivial⟩

theorem a75030 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1875.g75030 ⟨trivial, trivial, trivial, trivial⟩

theorem a75031 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1875.g75031 ⟨trivial, a75030, trivial⟩

theorem a75032 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1875.g75032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75033 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1875.g75033 ⟨a75032, trivial, trivial, trivial, trivial, trivial⟩

theorem a75034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1875.g75034 ⟨a75033, a75031, trivial, trivial⟩

theorem a75035 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1875.g75035 ⟨a75034, a75029, trivial⟩

theorem a75036 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1875.g75036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75037 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1875.g75037 ⟨a75036, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75038 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1875.g75038 ⟨a75037, trivial, trivial, trivial, trivial⟩

theorem a75039 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1875.g75039 ⟨a75038, a75035, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
