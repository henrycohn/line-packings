module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0272
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0273
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0274
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0275
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0067

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a10880 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0272.g10880 ⟨trivial, trivial, a10879, trivial⟩

theorem a10881 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0272.g10881 ⟨trivial, trivial, trivial⟩

theorem a10882 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10882 ⟨trivial, a10881, trivial⟩

theorem a10883 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0272.g10883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10884 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0272.g10884 ⟨trivial, trivial, trivial, trivial⟩

theorem a10885 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0272.g10885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10886 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0272.g10886 ⟨trivial, trivial, a10885, trivial⟩

theorem a10887 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10887 ⟨trivial, a10886, trivial⟩

theorem a10888 : GoodAt (mkPar 10 4) tab10 [7, 4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0272.g10888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10889 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0272.g10889 ⟨a10888, a10887, trivial, a10884, trivial, trivial, trivial, a10883, trivial⟩

theorem a10890 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0272.g10890 ⟨a10889, a10882, trivial, trivial, a10880, trivial⟩

theorem a10891 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0272.g10891 ⟨a10890, a10877, trivial⟩

theorem a10892 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0272.g10892 ⟨trivial, trivial, trivial⟩

theorem a10893 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10893 ⟨trivial, a10892, trivial⟩

theorem a10894 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0272.g10894 ⟨a10893, a10891, trivial⟩

theorem a10895 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0272.g10895 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10896 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0272.g10896 ⟨a10895, trivial, trivial⟩

theorem a10897 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10897 ⟨trivial, a10896, trivial⟩

theorem a10898 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0272.g10898 ⟨trivial, trivial, trivial, trivial⟩

theorem a10899 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10899 ⟨trivial, a10898, trivial⟩

theorem a10900 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0272.g10900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10901 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0272.g10901 ⟨a10900, a10899, trivial, trivial, trivial, trivial⟩

theorem a10902 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0272.g10902 ⟨a10901, a10897, trivial⟩

theorem a10903 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0272.g10903 ⟨trivial, trivial, trivial, trivial⟩

theorem a10904 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0272.g10904 ⟨trivial, trivial, a10903, trivial⟩

theorem a10905 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10905 ⟨trivial, a10904, trivial⟩

theorem a10906 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10906 ⟨trivial, a10905, trivial⟩

theorem a10907 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0272.g10907 ⟨trivial, trivial, trivial, trivial⟩

theorem a10908 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0272.g10908 ⟨trivial, trivial, trivial⟩

theorem a10909 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0272.g10909 ⟨trivial, a10908, trivial, trivial, trivial, trivial, a10907, trivial⟩

theorem a10910 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0272.g10910 ⟨a10909, a10906, a10902, trivial⟩

theorem a10911 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0272.g10911 ⟨trivial, trivial, trivial⟩

theorem a10912 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0272.g10912 ⟨trivial, trivial, trivial⟩

theorem a10913 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10913 ⟨trivial, a10912, trivial⟩

theorem a10914 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10914 ⟨trivial, a10913, trivial⟩

theorem a10915 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0272.g10915 ⟨trivial, a10914, trivial, a10911, trivial⟩

theorem a10916 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0272.g10916 ⟨trivial, trivial, trivial⟩

theorem a10917 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0272.g10917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10918 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0272.g10918 ⟨trivial, trivial, a10917, trivial⟩

theorem a10919 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0272.g10919 ⟨trivial, a10918, trivial⟩

theorem a10920 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0273.g10920 ⟨trivial, a10919, trivial, trivial, trivial⟩

theorem a10921 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0273.g10921 ⟨a10920, a10916, trivial⟩

theorem a10922 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0273.g10922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10923 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10923 ⟨trivial, a10922, trivial⟩

theorem a10924 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0273.g10924 ⟨trivial, a10923, trivial, trivial, trivial, trivial⟩

theorem a10925 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0273.g10925 ⟨a10924, a10921, trivial⟩

theorem a10926 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10926 ⟨trivial, trivial, trivial, trivial⟩

theorem a10927 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0273.g10927 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10928 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0273.g10928 ⟨a10927, a10926, trivial⟩

theorem a10929 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10929 ⟨trivial, a10928, trivial⟩

theorem a10930 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10930 ⟨trivial, trivial, trivial, trivial⟩

theorem a10931 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10931 ⟨trivial, trivial, trivial, trivial⟩

theorem a10932 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10932 ⟨trivial, a10931, trivial⟩

theorem a10933 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0273.g10933 ⟨trivial, a10932, trivial, trivial, trivial, a10930, trivial⟩

theorem a10934 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0273.g10934 ⟨a10933, a10929, a10925, trivial⟩

theorem a10935 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10935 ⟨trivial, a10934, trivial⟩

theorem a10936 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10936 ⟨trivial, trivial, trivial, trivial⟩

theorem a10937 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10937 ⟨trivial, trivial, trivial, trivial⟩

theorem a10938 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10938 ⟨trivial, a10937, trivial⟩

theorem a10939 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0273.g10939 ⟨trivial, a10938, trivial, a10936, trivial⟩

theorem a10940 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10940 ⟨trivial, trivial, trivial, trivial⟩

theorem a10941 : GoodAt (mkPar 10 4) tab10 [3, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0273.g10941 ⟨trivial, trivial, trivial, trivial, a10940, trivial⟩

theorem a10942 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10942 ⟨trivial, trivial, trivial, trivial⟩

theorem a10943 : GoodAt (mkPar 10 4) tab10 [2, 5, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10943 ⟨trivial, a10942, trivial⟩

theorem a10944 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0273.g10944 ⟨trivial, a10943, trivial, trivial, trivial⟩

theorem a10945 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10945 ⟨trivial, trivial, trivial, trivial⟩

theorem a10946 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 7, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10946 ⟨trivial, trivial, trivial, trivial⟩

theorem a10947 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10947 ⟨trivial, a10946, trivial⟩

theorem a10948 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0273.g10948 ⟨trivial, a10947, trivial, a10945, trivial⟩

theorem a10949 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0273.g10949 ⟨trivial, a10948, trivial⟩

theorem a10950 : GoodAt (mkPar 10 4) tab10 [8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0273.g10950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10951 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 86 Block0273.g10951 ⟨a10950, a10949, trivial, a10944, trivial, a10941, trivial, trivial, a10939, trivial⟩

theorem a10952 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0273.g10952 ⟨a10951, a10935, trivial, a10915, trivial, trivial, a10910, trivial⟩

theorem a10953 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0273.g10953 ⟨a10952, a10894, a10858, trivial⟩

theorem a10954 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0273.g10954 ⟨trivial, trivial, trivial⟩

theorem a10955 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0273.g10955 ⟨a10954, trivial⟩

theorem a10956 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0273.g10956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10957 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0273.g10957 ⟨a10956, trivial, trivial, trivial, trivial⟩

theorem a10958 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0273.g10958 ⟨a10957, a10955, trivial⟩

theorem a10959 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0273.g10959 ⟨trivial, trivial, trivial, trivial⟩

theorem a10960 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0274.g10960 ⟨trivial, trivial, trivial, trivial⟩

theorem a10961 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10961 ⟨trivial, a10960, trivial⟩

theorem a10962 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0274.g10962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10963 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0274.g10963 ⟨a10962, a10961, trivial, trivial, a10959, trivial⟩

theorem a10964 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0274.g10964 ⟨a10963, a10958, trivial⟩

theorem a10965 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0274.g10965 ⟨trivial, trivial, trivial⟩

theorem a10966 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0274.g10966 ⟨trivial, trivial, trivial⟩

theorem a10967 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10967 ⟨trivial, a10966, trivial⟩

theorem a10968 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0274.g10968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10969 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0274.g10969 ⟨a10968, a10967, trivial, trivial⟩

theorem a10970 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0274.g10970 ⟨a10969, trivial⟩

theorem a10971 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0274.g10971 ⟨trivial, trivial, trivial⟩

theorem a10972 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0274.g10972 ⟨trivial, trivial, trivial, trivial⟩

theorem a10973 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10973 ⟨trivial, a10972, trivial⟩

theorem a10974 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0274.g10974 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10975 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0274.g10975 ⟨a10974, a10973, trivial, a10971, trivial⟩

theorem a10976 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0274.g10976 ⟨a10975, a10970, trivial⟩

theorem a10977 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0274.g10977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10978 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0274.g10978 ⟨a10977, trivial, trivial, trivial⟩

theorem a10979 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0274.g10979 ⟨trivial, trivial, trivial, trivial⟩

theorem a10980 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0274.g10980 ⟨trivial, trivial, trivial⟩

theorem a10981 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0274.g10981 ⟨trivial, a10980, a10979, trivial⟩

theorem a10982 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10982 ⟨trivial, a10981, trivial⟩

theorem a10983 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0274.g10983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10984 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0274.g10984 ⟨a10983, a10982, trivial, trivial, a10978, trivial⟩

theorem a10985 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0274.g10985 ⟨a10984, a10976, trivial⟩

theorem a10986 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10986 ⟨trivial, a10985, trivial⟩

theorem a10987 : GoodAt (mkPar 10 4) tab10 [3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0274.g10987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10988 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0274.g10988 ⟨a10987, a10986, a10965, a10964, trivial⟩

theorem a10989 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0274.g10989 ⟨trivial, trivial, trivial, trivial⟩

theorem a10990 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0274.g10990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10991 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0274.g10991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10992 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10992 ⟨trivial, a10991, trivial⟩

theorem a10993 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0274.g10993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10994 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0274.g10994 ⟨a10993, a10992, trivial, a10990, trivial⟩

theorem a10995 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0274.g10995 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10996 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0274.g10996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10995, trivial⟩

theorem a10997 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0274.g10997 ⟨a10996, trivial, a10994, trivial⟩

theorem a10998 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0274.g10998 ⟨trivial, a10997, trivial⟩

theorem a10999 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0274.g10999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11000 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0275.g11000 ⟨trivial, trivial, a10999, trivial⟩

theorem a11001 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0275.g11001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11002 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0275.g11002 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11003 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11003 ⟨trivial, a11002, trivial⟩

theorem a11004 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0275.g11004 ⟨trivial, a11003, trivial, a11001, trivial⟩

theorem a11005 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11005 ⟨trivial, a11004, trivial⟩

theorem a11006 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0275.g11006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11007 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0275.g11007 ⟨a11006, a11005, trivial, trivial, a11000, trivial⟩

theorem a11008 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0275.g11008 ⟨a11007, a10998, a10989, trivial⟩

theorem a11009 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0275.g11009 ⟨a11008, trivial⟩

theorem a11010 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0275.g11010 ⟨trivial, trivial, trivial, trivial⟩

theorem a11011 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0275.g11011 ⟨trivial, trivial, a11010, trivial⟩

theorem a11012 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0275.g11012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11013 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0275.g11013 ⟨trivial, trivial, a11012, trivial⟩

theorem a11014 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11014 ⟨trivial, a11013, trivial⟩

theorem a11015 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0275.g11015 ⟨trivial, a11014, trivial, trivial, trivial, trivial, trivial⟩

theorem a11016 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0275.g11016 ⟨a11015, a11011, trivial⟩

theorem a11017 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0275.g11017 ⟨trivial, trivial, trivial, trivial⟩

theorem a11018 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0275.g11018 ⟨trivial, trivial, trivial, trivial⟩

theorem a11019 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0275.g11019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11020 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0275.g11020 ⟨a11019, trivial, a11018, trivial⟩

theorem a11021 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11021 ⟨trivial, a11020, trivial⟩

theorem a11022 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0275.g11022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11023 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11023 ⟨trivial, a11022, trivial⟩

theorem a11024 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0275.g11024 ⟨trivial, a11023, trivial, trivial, trivial, trivial, trivial⟩

theorem a11025 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0275.g11025 ⟨a11024, a11021, a11017, trivial⟩

theorem a11026 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11026 ⟨trivial, a11025, trivial⟩

theorem a11027 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0275.g11027 ⟨trivial, trivial, trivial, trivial⟩

theorem a11028 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0275.g11028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a11029 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11029 ⟨trivial, a11028, trivial⟩

theorem a11030 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0275.g11030 ⟨trivial, a11029, trivial, trivial, trivial⟩

theorem a11031 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11031 ⟨trivial, a11030, trivial⟩

theorem a11032 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0275.g11032 ⟨trivial, a11031, trivial, trivial, trivial, a11027, trivial⟩

theorem a11033 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0275.g11033 ⟨a11032, a11026, trivial, a11016, trivial⟩

theorem a11034 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0275.g11034 ⟨a11033, a11009, trivial⟩

theorem a11035 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0275.g11035 ⟨trivial, trivial, trivial, trivial⟩

theorem a11036 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0275.g11036 ⟨a11035, trivial, trivial⟩

theorem a11037 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0275.g11037 ⟨trivial, trivial, trivial⟩

theorem a11038 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0275.g11038 ⟨trivial, a11037, trivial⟩

theorem a11039 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0275.g11039 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
