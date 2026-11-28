module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0672
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0673
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0674
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0675
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0167

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a26880 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0672.g26880 ⟨a26879, a26872, trivial, trivial, trivial⟩

theorem a26881 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0672.g26881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26882 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0672.g26882 ⟨a26881, trivial, trivial, trivial, trivial⟩

theorem a26883 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26883 ⟨trivial, a26882, trivial⟩

theorem a26884 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0672.g26884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26885 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0672.g26885 ⟨a26884, a26883, trivial, trivial, trivial⟩

theorem a26886 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26886 ⟨trivial, a26885, trivial⟩

theorem a26887 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0672.g26887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26888 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26888 ⟨trivial, a26887, trivial⟩

theorem a26889 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0672.g26889 ⟨trivial, a26888, trivial, trivial, trivial, trivial, trivial⟩

theorem a26890 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0672.g26890 ⟨a26889, a26886, trivial, trivial, trivial, trivial⟩

theorem a26891 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0672.g26891 ⟨a26890, a26880, trivial⟩

theorem a26892 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0672.g26892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26893 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0672.g26893 ⟨a26892, trivial⟩

theorem a26894 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0672.g26894 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26895 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0672.g26895 ⟨a26894, trivial, trivial⟩

theorem a26896 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26896 ⟨trivial, a26895, trivial⟩

theorem a26897 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26897 ⟨trivial, a26896, trivial⟩

theorem a26898 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26898 ⟨trivial, a26897, trivial⟩

theorem a26899 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0672.g26899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26900 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0672.g26900 ⟨a26899, trivial, trivial, trivial⟩

theorem a26901 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26901 ⟨trivial, a26900, trivial⟩

theorem a26902 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26902 ⟨trivial, a26901, trivial⟩

theorem a26903 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0672.g26903 ⟨trivial, trivial, trivial, trivial⟩

theorem a26904 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26904 ⟨trivial, a26903, trivial⟩

theorem a26905 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26905 ⟨trivial, a26904, trivial⟩

theorem a26906 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26906 ⟨trivial, a26905, trivial⟩

theorem a26907 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0672.g26907 ⟨trivial, a26906, trivial, trivial, a26902, trivial⟩

theorem a26908 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0672.g26908 ⟨a26907, a26898, a26893, trivial⟩

theorem a26909 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0672.g26909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26910 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26910 ⟨trivial, a26909, trivial⟩

theorem a26911 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0672.g26911 ⟨trivial, a26910, trivial, trivial, trivial, trivial, trivial⟩

theorem a26912 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0672.g26912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26913 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0672.g26913 ⟨a26912, trivial, trivial, trivial, trivial⟩

theorem a26914 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26914 ⟨trivial, a26913, trivial⟩

theorem a26915 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0672.g26915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26916 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0672.g26916 ⟨a26915, a26914, a26911, trivial⟩

theorem a26917 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0672.g26917 ⟨trivial, a26916, trivial⟩

theorem a26918 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0672.g26918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26919 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0672.g26919 ⟨trivial, trivial, a26918, trivial⟩

theorem a26920 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0673.g26920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26921 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0673.g26921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26922 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26922 ⟨trivial, a26921, trivial⟩

theorem a26923 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0673.g26923 ⟨trivial, a26922, trivial, a26920, trivial⟩

theorem a26924 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26924 ⟨trivial, a26923, trivial⟩

theorem a26925 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0673.g26925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26926 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0673.g26926 ⟨a26925, a26924, trivial, trivial, trivial, trivial, a26919, trivial⟩

theorem a26927 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0673.g26927 ⟨a26926, a26917, trivial, trivial, trivial, trivial⟩

theorem a26928 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0673.g26928 ⟨a26927, a26908, a26891, trivial⟩

theorem a26929 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0673.g26929 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26930 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26930 ⟨trivial, a26929, trivial⟩

theorem a26931 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0673.g26931 ⟨trivial, trivial, trivial, trivial⟩

theorem a26932 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26932 ⟨trivial, a26931, trivial⟩

theorem a26933 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0673.g26933 ⟨trivial, a26932, trivial, trivial, trivial, trivial, trivial⟩

theorem a26934 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0673.g26934 ⟨a26933, trivial, a26930, trivial⟩

theorem a26935 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0673.g26935 ⟨trivial, trivial, trivial, trivial⟩

theorem a26936 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0673.g26936 ⟨trivial, trivial, trivial⟩

theorem a26937 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26937 ⟨trivial, a26936, trivial⟩

theorem a26938 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0673.g26938 ⟨trivial, a26937, trivial, trivial, trivial⟩

theorem a26939 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0673.g26939 ⟨trivial, trivial, trivial, trivial⟩

theorem a26940 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26940 ⟨trivial, a26939, trivial⟩

theorem a26941 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0673.g26941 ⟨trivial, a26940, trivial, trivial, trivial, trivial⟩

theorem a26942 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26942 ⟨trivial, a26941, trivial⟩

theorem a26943 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0673.g26943 ⟨trivial, a26942, trivial, trivial, trivial, trivial, trivial, a26938, trivial⟩

theorem a26944 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0673.g26944 ⟨a26943, a26935, trivial, a26934, trivial⟩

theorem a26945 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0673.g26945 ⟨a26944, a26928, trivial⟩

theorem a26946 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0673.g26946 ⟨trivial, trivial, trivial, trivial⟩

theorem a26947 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26947 ⟨trivial, a26946, trivial⟩

theorem a26948 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26948 ⟨trivial, a26947, trivial⟩

theorem a26949 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0673.g26949 ⟨a26948, a26945, trivial⟩

theorem a26950 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0673.g26950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26951 : GoodAt (mkPar 11 4) tab11 [5, 0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0673.g26951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26950, trivial⟩

theorem a26952 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0673.g26952 ⟨a26951, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26953 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26953 ⟨trivial, a26952, trivial⟩

theorem a26954 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0673.g26954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26955 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0673.g26955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26956 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0673.g26956 ⟨trivial, a26955, trivial⟩

theorem a26957 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0673.g26957 ⟨trivial, a26956, trivial, trivial, trivial, a26954, trivial⟩

theorem a26958 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0673.g26958 ⟨a26957, a26953, trivial, trivial, trivial, trivial⟩

theorem a26959 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0673.g26959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26960 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26960 ⟨trivial, a26959, trivial⟩

theorem a26961 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0674.g26961 ⟨trivial, a26960, trivial, trivial, trivial, trivial, trivial⟩

theorem a26962 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0674.g26962 ⟨a26961, a26958, trivial⟩

theorem a26963 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0674.g26963 ⟨trivial, trivial, trivial, trivial⟩

theorem a26964 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26964 ⟨trivial, a26963, trivial⟩

theorem a26965 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26965 ⟨trivial, a26964, trivial⟩

theorem a26966 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26966 ⟨trivial, a26965, trivial⟩

theorem a26967 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0674.g26967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26968 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0674.g26968 ⟨a26967, a26966, trivial, trivial⟩

theorem a26969 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0674.g26969 ⟨trivial, trivial, trivial, trivial⟩

theorem a26970 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26970 ⟨trivial, a26969, trivial⟩

theorem a26971 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0674.g26971 ⟨trivial, a26970, trivial, trivial, trivial, trivial⟩

theorem a26972 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0674.g26972 ⟨a26971, a26968, a26962, trivial⟩

theorem a26973 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0674.g26973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26974 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26974 ⟨trivial, a26973, trivial⟩

theorem a26975 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0674.g26975 ⟨trivial, trivial, a26974, trivial⟩

theorem a26976 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26976 ⟨trivial, a26975, trivial⟩

theorem a26977 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0674.g26977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26978 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26978 ⟨trivial, a26977, trivial⟩

theorem a26979 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0674.g26979 ⟨trivial, trivial, a26978, trivial⟩

theorem a26980 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0674.g26980 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26981 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26981 ⟨trivial, a26980, trivial⟩

theorem a26982 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0674.g26982 ⟨trivial, a26981, trivial, trivial, trivial, a26979, trivial⟩

theorem a26983 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0674.g26983 ⟨a26982, a26976, a26972, trivial⟩

theorem a26984 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0674.g26984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26985 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0674.g26985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26986 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0674.g26986 ⟨a26985, trivial, trivial, trivial, trivial⟩

theorem a26987 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0674.g26987 ⟨a26986, trivial⟩

theorem a26988 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0674.g26988 ⟨trivial, a26987, trivial, a26984, trivial⟩

theorem a26989 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0674.g26989 ⟨trivial, trivial, trivial, trivial⟩

theorem a26990 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26990 ⟨trivial, a26989, trivial⟩

theorem a26991 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0674.g26991 ⟨trivial, a26990, a26988, trivial⟩

theorem a26992 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0674.g26992 ⟨trivial, trivial, trivial⟩

theorem a26993 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0674.g26993 ⟨trivial, trivial, a26992, trivial⟩

theorem a26994 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0674.g26994 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26995 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0674.g26995 ⟨a26994, trivial, trivial⟩

theorem a26996 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0674.g26996 ⟨trivial, trivial, trivial⟩

theorem a26997 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0674.g26997 ⟨trivial, a26996, trivial⟩

theorem a26998 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0674.g26998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26999 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0674.g26999 ⟨a26998, a26997, a26995, trivial⟩

theorem a27000 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27000 ⟨trivial, a26999, trivial⟩

theorem a27001 : GoodAt (mkPar 11 4) tab11 [3, 3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0675.g27001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27002 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0675.g27002 ⟨a27001, a27000, trivial, a26993, trivial⟩

theorem a27003 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0675.g27003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27004 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0675.g27004 ⟨a27003, trivial, trivial, trivial, trivial, trivial⟩

theorem a27005 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27005 ⟨trivial, a27004, trivial⟩

theorem a27006 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0675.g27006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27007 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0675.g27007 ⟨trivial, trivial, trivial, trivial, trivial, a27006, trivial⟩

theorem a27008 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0675.g27008 ⟨a27007, a27005, trivial, trivial, trivial, trivial⟩

theorem a27009 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0675.g27009 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27010 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27010 ⟨trivial, a27009, trivial⟩

theorem a27011 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0675.g27011 ⟨trivial, a27010, trivial, trivial, trivial, trivial, trivial⟩

theorem a27012 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0675.g27012 ⟨a27011, trivial, a27008, trivial⟩

theorem a27013 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0675.g27013 ⟨trivial, trivial, trivial, trivial⟩

theorem a27014 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0675.g27014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27015 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27015 ⟨trivial, a27014, trivial⟩

theorem a27016 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27016 ⟨trivial, a27015, trivial⟩

theorem a27017 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27017 ⟨trivial, a27016, trivial⟩

theorem a27018 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0675.g27018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27019 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0675.g27019 ⟨a27018, a27017, trivial, a27013, trivial⟩

theorem a27020 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0675.g27020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27021 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0675.g27021 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27022 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27022 ⟨trivial, a27021, trivial⟩

theorem a27023 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0675.g27023 ⟨trivial, a27022, trivial, a27020, trivial⟩

theorem a27024 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27024 ⟨trivial, a27023, trivial⟩

theorem a27025 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0675.g27025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27026 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0675.g27026 ⟨a27025, a27024, trivial, trivial, trivial, trivial, trivial⟩

theorem a27027 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0675.g27027 ⟨a27026, a27019, a27012, trivial⟩

theorem a27028 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0675.g27028 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27029 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0675.g27029 ⟨trivial, trivial, a27028, trivial⟩

theorem a27030 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0675.g27030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27031 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27031 ⟨trivial, a27030, trivial⟩

theorem a27032 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0675.g27032 ⟨trivial, a27031, trivial, trivial, trivial, trivial, trivial⟩

theorem a27033 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0675.g27033 ⟨a27032, trivial, a27029, trivial⟩

theorem a27034 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27034 ⟨trivial, a27033, trivial⟩

theorem a27035 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0675.g27035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27036 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0675.g27036 ⟨trivial, trivial, a27035, trivial⟩

theorem a27037 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0675.g27037 ⟨trivial, trivial, a27036, trivial⟩

theorem a27038 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0675.g27038 ⟨trivial, trivial, trivial, trivial⟩

theorem a27039 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0675.g27039 ⟨trivial, a27038, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
