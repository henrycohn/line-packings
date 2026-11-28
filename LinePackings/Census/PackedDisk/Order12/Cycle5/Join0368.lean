module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1472
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1473
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1474
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1475
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0367

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a58880 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1472.g58880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1472.g58881 ⟨a58880, a58879, trivial, trivial, trivial, a58877, trivial⟩

theorem a58882 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1472.g58882 ⟨a58881, trivial, trivial⟩

theorem a58883 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58884 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1472.g58884 ⟨a58883, a58882, trivial⟩

theorem a58885 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1472.g58885 ⟨trivial, a58884, trivial⟩

theorem a58886 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1472.g58886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58887 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1472.g58887 ⟨a58886, a58885, a58876, trivial, trivial⟩

theorem a58888 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1472.g58888 ⟨trivial, trivial, trivial, trivial⟩

theorem a58889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1472.g58890 ⟨a58889, trivial, trivial⟩

theorem a58891 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1472.g58891 ⟨trivial, a58890, trivial⟩

theorem a58892 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1472.g58892 ⟨trivial, a58891, trivial⟩

theorem a58893 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1472.g58893 ⟨trivial, a58892, trivial, trivial⟩

theorem a58894 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58895 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1472.g58895 ⟨a58894, trivial, trivial⟩

theorem a58896 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58897 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1472.g58897 ⟨a58896, a58895, trivial⟩

theorem a58898 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1472.g58898 ⟨trivial, a58897, trivial⟩

theorem a58899 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1472.g58899 ⟨trivial, trivial, trivial⟩

theorem a58900 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1472.g58900 ⟨trivial, a58899, trivial, trivial⟩

theorem a58901 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1472.g58901 ⟨trivial, trivial, a58900, trivial, trivial, trivial, trivial, trivial⟩

theorem a58902 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1472.g58902 ⟨a58901, a58898, a58893, trivial, trivial⟩

theorem a58903 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1472.g58903 ⟨trivial, a58902, trivial⟩

theorem a58904 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1472.g58904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58905 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1472.g58905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a58904, trivial⟩

theorem a58906 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1472.g58906 ⟨a58905, a58903, a58888, trivial, a58887, trivial⟩

theorem a58907 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1472.g58907 ⟨trivial, trivial, trivial, trivial⟩

theorem a58908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 13 Block1472.g58908 ⟨trivial, trivial, a58907, trivial, trivial⟩

theorem a58909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58910 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1472.g58910 ⟨a58909, trivial, trivial⟩

theorem a58911 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1472.g58912 ⟨a58911, a58910, trivial⟩

theorem a58913 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1472.g58913 ⟨trivial, trivial, trivial, trivial⟩

theorem a58914 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1472.g58914 ⟨a58913, trivial, a58912, trivial⟩

theorem a58915 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1472.g58915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58916 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1472.g58916 ⟨a58915, trivial, trivial, trivial⟩

theorem a58917 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1472.g58917 ⟨trivial, trivial, a58916, trivial⟩

theorem a58918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1472.g58918 ⟨trivial, a58917, trivial, trivial⟩

theorem a58919 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1472.g58919 ⟨trivial, trivial, trivial, trivial⟩

theorem a58920 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58921 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1473.g58921 ⟨trivial, trivial, trivial, trivial⟩

theorem a58922 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58922 ⟨trivial, a58921, trivial⟩

theorem a58923 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1473.g58923 ⟨trivial, a58922, trivial, trivial⟩

theorem a58924 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1473.g58924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58925 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1473.g58925 ⟨a58924, a58923, a58920, trivial, trivial, trivial, a58919, trivial⟩

theorem a58926 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1473.g58926 ⟨a58925, a58918, trivial, trivial⟩

theorem a58927 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1473.g58927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58928 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1473.g58928 ⟨a58927, trivial, trivial, trivial⟩

theorem a58929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58929 ⟨trivial, a58928, trivial⟩

theorem a58930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58930 ⟨trivial, a58929, trivial⟩

theorem a58931 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58932 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1473.g58932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a58931, trivial⟩

theorem a58933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1473.g58933 ⟨a58932, a58930, trivial, trivial⟩

theorem a58934 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1473.g58934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58935 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1473.g58935 ⟨a58934, trivial, trivial, trivial⟩

theorem a58936 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58936 ⟨trivial, a58935, trivial⟩

theorem a58937 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58937 ⟨trivial, a58936, trivial⟩

theorem a58938 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58938 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58939 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1473.g58939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a58938, trivial⟩

theorem a58940 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1473.g58940 ⟨a58939, a58937, trivial, trivial⟩

theorem a58941 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58941 ⟨trivial, a58940, trivial⟩

theorem a58942 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1473.g58942 ⟨trivial, a58941, a58933, trivial⟩

theorem a58943 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58944 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1473.g58944 ⟨trivial, trivial, trivial, trivial⟩

theorem a58945 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58945 ⟨trivial, a58944, trivial⟩

theorem a58946 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1473.g58946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58947 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1473.g58947 ⟨a58946, a58945, a58943, trivial, trivial⟩

theorem a58948 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58948 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58949 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58950 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1473.g58950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58951 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58951 ⟨trivial, a58950, trivial⟩

theorem a58952 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1473.g58952 ⟨trivial, a58951, a58949, trivial⟩

theorem a58953 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1473.g58953 ⟨trivial, trivial, trivial, trivial⟩

theorem a58954 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58954 ⟨trivial, a58953, trivial⟩

theorem a58955 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1473.g58955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58956 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1473.g58956 ⟨a58955, a58954, a58952, a58948, trivial, trivial, a58947, trivial⟩

theorem a58957 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1473.g58957 ⟨a58956, a58942, a58926, trivial⟩

theorem a58958 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1473.g58958 ⟨trivial, trivial, trivial, trivial⟩

theorem a58959 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1473.g58959 ⟨trivial, a58958, trivial⟩

theorem a58960 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1474.g58960 ⟨a58959, a58957, trivial⟩

theorem a58961 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58961 ⟨trivial, trivial, trivial, trivial⟩

theorem a58962 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1474.g58962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58963 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1474.g58963 ⟨trivial, a58962, a58961, trivial⟩

theorem a58964 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1474.g58964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58965 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58965 ⟨trivial, trivial, trivial, trivial⟩

theorem a58966 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1474.g58966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58967 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58967 ⟨trivial, trivial, trivial, trivial⟩

theorem a58968 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1474.g58968 ⟨trivial, a58967, trivial⟩

theorem a58969 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 8 Block1474.g58969 ⟨trivial, a58968, a58966, a58965, trivial⟩

theorem a58970 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1474.g58970 ⟨trivial, a58969, trivial⟩

theorem a58971 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1474.g58971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58972 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1474.g58972 ⟨a58971, a58970, trivial, a58964, trivial, trivial, trivial, a58963, trivial⟩

theorem a58973 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1474.g58973 ⟨a58972, a58960, a58914, a58908, trivial, trivial⟩

theorem a58974 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1474.g58974 ⟨trivial, trivial, trivial⟩

theorem a58975 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1474.g58975 ⟨a58974, trivial⟩

theorem a58976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1474.g58976 ⟨trivial, a58975, trivial, trivial, trivial⟩

theorem a58977 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58977 ⟨trivial, trivial, trivial, trivial⟩

theorem a58978 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1474.g58978 ⟨a58977, trivial, a58976, trivial⟩

theorem a58979 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58979 ⟨trivial, trivial, trivial, trivial⟩

theorem a58980 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1474.g58980 ⟨trivial, a58979, trivial⟩

theorem a58981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1474.g58981 ⟨trivial, trivial, a58980, trivial⟩

theorem a58982 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1474.g58982 ⟨trivial, trivial, a58981, trivial⟩

theorem a58983 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1474.g58983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58984 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1474.g58984 ⟨a58983, trivial, trivial, trivial⟩

theorem a58985 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1474.g58985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58986 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1474.g58986 ⟨a58985, trivial, a58984, trivial⟩

theorem a58987 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58987 ⟨trivial, trivial, trivial, trivial⟩

theorem a58988 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1474.g58988 ⟨trivial, a58987, trivial⟩

theorem a58989 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1474.g58989 ⟨trivial, a58988, trivial, trivial⟩

theorem a58990 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58990 ⟨trivial, trivial, trivial, trivial⟩

theorem a58991 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58991 ⟨trivial, trivial, trivial, trivial⟩

theorem a58992 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block1474.g58992 ⟨trivial, trivial, a58991, trivial, trivial, trivial, a58990, trivial⟩

theorem a58993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1474.g58993 ⟨a58992, a58989, trivial, trivial⟩

theorem a58994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1474.g58994 ⟨trivial, trivial, trivial, trivial⟩

theorem a58995 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1474.g58995 ⟨trivial, a58994, trivial⟩

theorem a58996 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1474.g58996 ⟨trivial, a58995, trivial, trivial, trivial⟩

theorem a58997 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1474.g58997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58998 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1474.g58998 ⟨trivial, a58997, trivial⟩

theorem a58999 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1474.g58999 ⟨trivial, a58998, trivial, trivial, trivial, a58996, trivial⟩

theorem a59000 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1475.g59000 ⟨a58999, trivial, a58993, trivial⟩

theorem a59001 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59001 ⟨trivial, a59000, trivial⟩

theorem a59002 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59002 ⟨trivial, trivial, trivial, trivial⟩

theorem a59003 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1475.g59003 ⟨a59002, a59001, a58986, trivial⟩

theorem a59004 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59004 ⟨trivial, trivial, trivial, trivial⟩

theorem a59005 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1475.g59005 ⟨trivial, trivial, a59004, trivial⟩

theorem a59006 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1475.g59006 ⟨trivial, a59005, trivial, trivial⟩

theorem a59007 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59007 ⟨trivial, trivial, trivial, trivial⟩

theorem a59008 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1475.g59008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59009 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59009 ⟨trivial, trivial, trivial, trivial⟩

theorem a59010 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1475.g59010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59011 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1475.g59011 ⟨a59010, a59009, a59008, trivial, trivial, trivial, a59007, trivial⟩

theorem a59012 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1475.g59012 ⟨a59011, a59006, trivial, trivial⟩

theorem a59013 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59013 ⟨trivial, trivial, trivial, trivial⟩

theorem a59014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59014 ⟨trivial, a59013, trivial⟩

theorem a59015 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59015 ⟨trivial, a59014, trivial⟩

theorem a59016 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1475.g59016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1475.g59017 ⟨a59016, a59015, trivial, trivial⟩

theorem a59018 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1475.g59018 ⟨trivial, trivial, a59017, trivial⟩

theorem a59019 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59019 ⟨trivial, trivial, trivial, trivial⟩

theorem a59020 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59020 ⟨trivial, a59019, trivial⟩

theorem a59021 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1475.g59021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1475.g59022 ⟨a59021, a59020, trivial, trivial, trivial⟩

theorem a59023 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1475.g59023 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59024 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1475.g59024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59025 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59025 ⟨trivial, a59024, trivial⟩

theorem a59026 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1475.g59026 ⟨trivial, a59025, a59023, trivial⟩

theorem a59027 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1475.g59027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59028 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 46 Block1475.g59028 ⟨a59027, trivial, a59026, trivial, trivial, trivial, a59022, trivial⟩

theorem a59029 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1475.g59029 ⟨a59028, a59018, a59012, trivial⟩

theorem a59030 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59030 ⟨trivial, a59029, trivial⟩

theorem a59031 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59031 ⟨trivial, trivial, trivial, trivial⟩

theorem a59032 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1475.g59032 ⟨trivial, trivial, trivial, a59031, trivial⟩

theorem a59033 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1475.g59033 ⟨trivial, trivial, trivial, trivial⟩

theorem a59034 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1475.g59034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59035 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1475.g59035 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59036 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59036 ⟨trivial, a59035, trivial⟩

theorem a59037 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1475.g59037 ⟨trivial, a59036, trivial, a59034, trivial⟩

theorem a59038 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1475.g59038 ⟨trivial, a59037, trivial⟩

theorem a59039 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1475.g59039 ⟨trivial, a59038, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
