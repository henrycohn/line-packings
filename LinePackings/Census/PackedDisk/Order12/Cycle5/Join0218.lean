module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0872
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0873
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0874
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0875
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0215
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0217

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a34880 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34881 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34881 ⟨trivial, a34880, trivial⟩

theorem a34882 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block0872.g34882 ⟨trivial, a34881, trivial, a34879, trivial, trivial, trivial, a34877, trivial⟩

theorem a34883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0872.g34883 ⟨a34882, a34876, a34867, trivial, trivial⟩

theorem a34884 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34884 ⟨trivial, a34883, trivial⟩

theorem a34885 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34886 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34886 ⟨trivial, trivial, trivial, trivial⟩

theorem a34887 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34887 ⟨trivial, a34886, trivial⟩

theorem a34888 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34889 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block0872.g34889 ⟨a34888, a34887, trivial, a34885, trivial, trivial⟩

theorem a34890 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34891 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34891 ⟨trivial, a34890, trivial⟩

theorem a34892 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0872.g34892 ⟨trivial, a34891, trivial, trivial, trivial, trivial⟩

theorem a34893 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34893 ⟨trivial, a34892, trivial⟩

theorem a34894 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34895 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0872.g34895 ⟨a34894, a34893, trivial, trivial, trivial, trivial, a34889, trivial⟩

theorem a34896 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0872.g34896 ⟨a34895, a34884, a34857, a34850, trivial⟩

theorem a34897 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34898 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34899 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34899 ⟨trivial, a34898, trivial⟩

theorem a34900 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0872.g34900 ⟨trivial, a34899, trivial, a34897, trivial⟩

theorem a34901 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34901 ⟨trivial, a34900, trivial⟩

theorem a34902 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0872.g34902 ⟨a34901, a34896, trivial⟩

theorem a34903 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34903 ⟨trivial, trivial, trivial, trivial⟩

theorem a34904 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34904 ⟨trivial, a34903, trivial⟩

theorem a34905 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0872.g34905 ⟨trivial, a34904, trivial, trivial, trivial⟩

theorem a34906 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0872.g34906 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34907 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34908 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0872.g34908 ⟨trivial, trivial, a34907, trivial, trivial⟩

theorem a34909 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34909 ⟨trivial, a34908, trivial⟩

theorem a34910 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34911 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block0872.g34911 ⟨a34910, a34909, trivial, a34906, a34905, trivial⟩

theorem a34912 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34912 ⟨trivial, trivial, trivial, trivial⟩

theorem a34913 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34913 ⟨trivial, trivial, trivial, trivial⟩

theorem a34914 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34915 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0872.g34915 ⟨a34914, trivial, trivial, trivial⟩

theorem a34916 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34916 ⟨trivial, a34915, trivial⟩

theorem a34917 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0872.g34917 ⟨trivial, a34916, trivial, trivial, trivial, trivial⟩

theorem a34918 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34919 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34919 ⟨trivial, trivial, trivial, trivial⟩

theorem a34920 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0873.g34920 ⟨trivial, trivial, trivial, trivial⟩

theorem a34921 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34921 ⟨trivial, a34920, trivial⟩

theorem a34922 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0873.g34922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34923 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0873.g34923 ⟨a34922, a34921, a34919, a34918, trivial, trivial⟩

theorem a34924 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34924 ⟨trivial, a34923, trivial⟩

theorem a34925 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0873.g34925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34926 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0873.g34926 ⟨a34925, a34924, trivial, trivial, a34917, trivial⟩

theorem a34927 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34927 ⟨trivial, a34926, trivial⟩

theorem a34928 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0873.g34928 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34929 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0873.g34929 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34930 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0873.g34930 ⟨a34929, trivial⟩

theorem a34931 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0873.g34931 ⟨a34930, trivial, trivial, trivial, trivial, trivial, trivial, a34928, trivial⟩

theorem a34932 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0873.g34932 ⟨a34931, a34927, a34913, a34912, trivial, trivial, trivial, a34911, trivial⟩

theorem a34933 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0873.g34933 ⟨a34932, a34902, a34819, trivial, trivial, a34808, trivial⟩

theorem a34934 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0873.g34934 ⟨a34933, a34742, a34453, trivial⟩

theorem a34935 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0873.g34935 ⟨a34934, trivial⟩

theorem a34936 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0873.g34936 ⟨trivial, trivial, trivial, trivial⟩

theorem a34937 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0873.g34937 ⟨a34936, trivial, trivial⟩

theorem a34938 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0873.g34938 ⟨trivial, trivial, trivial, trivial⟩

theorem a34939 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34939 ⟨trivial, a34938, trivial⟩

theorem a34940 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0873.g34940 ⟨trivial, a34939, trivial, trivial, trivial, trivial⟩

theorem a34941 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0873.g34941 ⟨a34940, a34937, trivial, trivial⟩

theorem a34942 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34943 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34943 ⟨trivial, a34942, trivial⟩

theorem a34944 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34944 ⟨trivial, a34943, trivial⟩

theorem a34945 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0873.g34945 ⟨trivial, trivial, trivial⟩

theorem a34946 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0873.g34946 ⟨trivial, trivial, trivial⟩

theorem a34947 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 159 Block0873.g34947 ⟨trivial, a34946, a34945, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0873.g34948 ⟨a34947, a34944, trivial, trivial⟩

theorem a34949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34949 ⟨trivial, a34948, trivial⟩

theorem a34950 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34950 ⟨trivial, a34949, trivial⟩

theorem a34951 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34952 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34952 ⟨trivial, a34951, trivial⟩

theorem a34953 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34953 ⟨trivial, a34952, trivial⟩

theorem a34954 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0873.g34954 ⟨trivial, trivial, trivial, trivial⟩

theorem a34955 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34955 ⟨trivial, a34954, trivial⟩

theorem a34956 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block0873.g34956 ⟨trivial, a34955, a34953, trivial, trivial, trivial, trivial⟩

theorem a34957 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0873.g34957 ⟨a34956, a34950, trivial, trivial⟩

theorem a34958 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34958 ⟨trivial, a34957, trivial⟩

theorem a34959 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0873.g34959 ⟨trivial, trivial, trivial, trivial⟩

theorem a34960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0874.g34960 ⟨trivial, a34959, trivial, trivial⟩

theorem a34961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34961 ⟨trivial, trivial, trivial, trivial⟩

theorem a34962 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34962 ⟨trivial, a34961, trivial⟩

theorem a34963 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0874.g34963 ⟨trivial, a34962, trivial, trivial, trivial⟩

theorem a34964 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34964 ⟨trivial, a34963, trivial⟩

theorem a34965 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0874.g34965 ⟨trivial, a34964, trivial, trivial, trivial, a34960, trivial⟩

theorem a34966 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0874.g34966 ⟨a34965, a34958, a34941, trivial⟩

theorem a34967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0874.g34967 ⟨trivial, trivial, trivial⟩

theorem a34968 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0874.g34968 ⟨trivial, trivial, a34967, trivial⟩

theorem a34969 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0874.g34969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34970 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34970 ⟨trivial, a34969, trivial⟩

theorem a34971 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34971 ⟨trivial, a34970, trivial⟩

theorem a34972 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0874.g34972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0874.g34973 ⟨a34972, a34971, trivial, trivial⟩

theorem a34974 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0874.g34974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34975 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0874.g34975 ⟨a34974, trivial, trivial, trivial, trivial⟩

theorem a34976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34976 ⟨trivial, a34975, trivial⟩

theorem a34977 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34977 ⟨trivial, a34976, trivial⟩

theorem a34978 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34979 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34979 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34980 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34980 ⟨trivial, a34979, trivial⟩

theorem a34981 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34981 ⟨trivial, a34980, trivial⟩

theorem a34982 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0874.g34982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34983 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34983 ⟨trivial, a34982, trivial⟩

theorem a34984 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block0874.g34984 ⟨trivial, a34983, a34981, trivial, trivial, trivial, trivial, a34978, trivial⟩

theorem a34985 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0874.g34985 ⟨a34984, a34977, trivial, trivial⟩

theorem a34986 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34986 ⟨trivial, a34985, trivial⟩

theorem a34987 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34987 ⟨trivial, trivial, trivial, trivial⟩

theorem a34988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0874.g34988 ⟨a34987, a34986, a34973, trivial⟩

theorem a34989 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34989 ⟨trivial, trivial, trivial, trivial⟩

theorem a34990 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34990 ⟨trivial, trivial, trivial, trivial⟩

theorem a34991 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0874.g34991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34992 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0874.g34992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34993 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34993 ⟨trivial, a34992, trivial⟩

theorem a34994 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0874.g34994 ⟨trivial, a34993, trivial, trivial, trivial⟩

theorem a34995 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34995 ⟨trivial, a34994, trivial⟩

theorem a34996 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0874.g34996 ⟨trivial, a34995, a34991, trivial⟩

theorem a34997 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34997 ⟨trivial, trivial, trivial, trivial⟩

theorem a34998 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0874.g34998 ⟨trivial, a34997, trivial, trivial⟩

theorem a34999 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34999 ⟨trivial, a34998, trivial⟩

theorem a35000 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0875.g35000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35001 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0875.g35001 ⟨a35000, a34999, a34996, a34990, trivial, trivial, a34989, trivial⟩

theorem a35002 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0875.g35002 ⟨a35001, a34988, trivial, trivial⟩

theorem a35003 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35004 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35004 ⟨trivial, a35003, trivial⟩

theorem a35005 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35005 ⟨trivial, a35004, trivial⟩

theorem a35006 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0875.g35006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0875.g35007 ⟨a35006, a35005, trivial, trivial⟩

theorem a35008 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35008 ⟨trivial, a35007, trivial⟩

theorem a35009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35009 ⟨trivial, a35008, trivial⟩

theorem a35010 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35011 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35011 ⟨trivial, a35010, trivial⟩

theorem a35012 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35012 ⟨trivial, a35011, trivial⟩

theorem a35013 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35013 ⟨trivial, trivial, trivial, trivial⟩

theorem a35014 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0875.g35014 ⟨a35013, trivial⟩

theorem a35015 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block0875.g35015 ⟨trivial, a35014, a35012, trivial, trivial, trivial, trivial⟩

theorem a35016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0875.g35016 ⟨a35015, a35009, trivial, trivial⟩

theorem a35017 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35017 ⟨trivial, a35016, trivial⟩

theorem a35018 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35018 ⟨trivial, trivial, trivial, trivial⟩

theorem a35019 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35019 ⟨trivial, a35018, trivial⟩

theorem a35020 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0875.g35020 ⟨trivial, a35019, trivial, trivial, trivial⟩

theorem a35021 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35021 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35022 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35022 ⟨trivial, a35021, trivial⟩

theorem a35023 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0875.g35023 ⟨trivial, a35022, trivial, trivial, trivial⟩

theorem a35024 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35024 ⟨trivial, a35023, trivial⟩

theorem a35025 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0875.g35025 ⟨trivial, a35024, trivial, trivial⟩

theorem a35026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35026 ⟨trivial, trivial, trivial, trivial⟩

theorem a35027 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35027 ⟨trivial, a35026, trivial⟩

theorem a35028 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0875.g35028 ⟨trivial, a35027, trivial, trivial, trivial⟩

theorem a35029 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35029 ⟨trivial, a35028, trivial⟩

theorem a35030 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0875.g35030 ⟨trivial, a35029, a35025, trivial, trivial, a35020, trivial⟩

theorem a35031 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0875.g35031 ⟨a35030, a35017, a35002, trivial⟩

theorem a35032 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35032 ⟨trivial, trivial, trivial, trivial⟩

theorem a35033 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0875.g35033 ⟨trivial, trivial, a35032, trivial⟩

theorem a35034 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35034 ⟨trivial, a35033, trivial⟩

theorem a35035 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0875.g35035 ⟨a35034, a35031, trivial⟩

theorem a35036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35037 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0875.g35037 ⟨trivial, a35036, trivial, trivial⟩

theorem a35038 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35038 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35039 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35039 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
