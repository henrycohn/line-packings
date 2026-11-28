module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0872
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0873
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0874
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0875
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0216
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0217

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a34880 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0872.g34880 ⟨trivial, trivial, a34879, trivial, trivial⟩

theorem a34881 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0872.g34881 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34882 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34883 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34884 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34884 ⟨trivial, a34883, trivial⟩

theorem a34885 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34886 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0872.g34886 ⟨a34885, a34884, trivial, a34882, a34881, trivial, trivial, a34880, trivial⟩

theorem a34887 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0872.g34887 ⟨a34886, a34878, a34873, trivial, trivial⟩

theorem a34888 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34888 ⟨trivial, a34887, trivial⟩

theorem a34889 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0872.g34889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34890 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34891 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0872.g34891 ⟨a34890, trivial, a34889, trivial, trivial⟩

theorem a34892 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34893 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34894 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34894 ⟨trivial, trivial, trivial, trivial⟩

theorem a34895 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34895 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34896 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34896 ⟨trivial, a34895, trivial⟩

theorem a34897 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34898 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0872.g34898 ⟨a34897, a34896, trivial, trivial, trivial, trivial⟩

theorem a34899 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34899 ⟨trivial, a34898, trivial⟩

theorem a34900 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34901 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 6 Block0872.g34901 ⟨a34900, a34899, a34894, a34893, a34892, trivial, trivial, a34891, trivial⟩

theorem a34902 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0872.g34902 ⟨a34901, a34888, a34871, a34862, trivial, trivial⟩

theorem a34903 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0872.g34903 ⟨trivial, trivial, trivial⟩

theorem a34904 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0872.g34904 ⟨trivial, a34903, trivial, trivial, trivial, trivial⟩

theorem a34905 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34905 ⟨trivial, a34904, trivial⟩

theorem a34906 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0872.g34906 ⟨a34905, a34902, trivial⟩

theorem a34907 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0872.g34907 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34908 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34909 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0872.g34909 ⟨a34908, trivial, trivial, trivial, trivial⟩

theorem a34910 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0872.g34910 ⟨trivial, a34909, trivial⟩

theorem a34911 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34912 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0872.g34912 ⟨a34911, a34910, a34907, trivial, trivial, trivial⟩

theorem a34913 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0872.g34913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34914 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0872.g34914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34915 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0872.g34915 ⟨trivial, trivial, a34914, trivial⟩

theorem a34916 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0872.g34916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34917 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34917 ⟨trivial, trivial, trivial, trivial⟩

theorem a34918 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0872.g34918 ⟨trivial, trivial, trivial, trivial⟩

theorem a34919 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0872.g34919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34920 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0873.g34920 ⟨a34919, a34918, trivial, trivial, trivial, trivial⟩

theorem a34921 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34921 ⟨trivial, a34920, trivial⟩

theorem a34922 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0873.g34922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34923 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0873.g34923 ⟨a34922, a34921, a34917, a34916, trivial, trivial, trivial⟩

theorem a34924 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34924 ⟨trivial, a34923, trivial⟩

theorem a34925 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0873.g34925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34926 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0873.g34926 ⟨a34925, trivial⟩

theorem a34927 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 63 Block0873.g34927 ⟨a34926, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34928 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0873.g34928 ⟨a34927, a34924, a34915, a34913, trivial, trivial, trivial, a34912, trivial⟩

theorem a34929 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0873.g34929 ⟨a34928, a34906, a34860, a34853, trivial, a34848, trivial⟩

theorem a34930 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0873.g34930 ⟨a34929, a34819, a34652, a34634, trivial⟩

theorem a34931 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0873.g34931 ⟨a34930, trivial⟩

theorem a34932 : GoodAt (mkPar 11 4) tab11 [3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34932 ⟨trivial, a34931, trivial⟩

theorem a34933 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34934 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0873.g34934 ⟨a34933, trivial, trivial, trivial⟩

theorem a34935 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34936 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0873.g34936 ⟨a34935, a34934, trivial⟩

theorem a34937 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0873.g34937 ⟨trivial, trivial, trivial, trivial⟩

theorem a34938 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0873.g34938 ⟨a34937, trivial, a34936, trivial⟩

theorem a34939 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34940 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0873.g34940 ⟨a34939, trivial, trivial, trivial⟩

theorem a34941 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0873.g34941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34942 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0873.g34942 ⟨a34941, trivial, trivial, trivial, trivial⟩

theorem a34943 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0873.g34943 ⟨a34942, a34940, trivial⟩

theorem a34944 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34944 ⟨trivial, a34943, trivial⟩

theorem a34945 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34946 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0873.g34946 ⟨a34945, a34944, a34938, trivial⟩

theorem a34947 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34948 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34948 ⟨trivial, a34947, trivial⟩

theorem a34949 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34949 ⟨trivial, a34948, trivial⟩

theorem a34950 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0873.g34950 ⟨a34949, trivial⟩

theorem a34951 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0873.g34951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34952 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0873.g34952 ⟨a34951, trivial, trivial⟩

theorem a34953 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34953 ⟨trivial, a34952, trivial⟩

theorem a34954 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0873.g34954 ⟨trivial, a34953, trivial⟩

theorem a34955 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0873.g34955 ⟨a34954, a34950, trivial⟩

theorem a34956 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0873.g34956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34957 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0873.g34957 ⟨trivial, trivial, trivial, a34956, trivial⟩

theorem a34958 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0873.g34958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34959 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0873.g34959 ⟨a34958, trivial, trivial, trivial⟩

theorem a34960 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0874.g34960 ⟨trivial, trivial, a34959, trivial⟩

theorem a34961 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0874.g34961 ⟨trivial, trivial, trivial⟩

theorem a34962 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0874.g34962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34963 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0874.g34963 ⟨a34962, a34961, trivial, trivial⟩

theorem a34964 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34964 ⟨trivial, a34963, trivial⟩

theorem a34965 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0874.g34965 ⟨trivial, a34964, a34960, trivial, trivial⟩

theorem a34966 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0874.g34966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34967 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0874.g34967 ⟨a34966, trivial, trivial, trivial, trivial⟩

theorem a34968 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34968 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34969 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0874.g34969 ⟨a34968, a34967, trivial⟩

theorem a34970 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34970 ⟨trivial, trivial, trivial, trivial⟩

theorem a34971 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0874.g34971 ⟨a34970, trivial, a34969, trivial⟩

theorem a34972 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34972 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34973 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34974 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34974 ⟨trivial, a34973, trivial⟩

theorem a34975 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0874.g34975 ⟨trivial, a34974, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34976 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 13 Block0874.g34976 ⟨a34975, trivial, trivial, a34972, trivial, trivial⟩

theorem a34977 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34977 ⟨trivial, trivial, trivial, trivial⟩

theorem a34978 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34979 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0874.g34979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34980 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0874.g34980 ⟨a34979, trivial, trivial, trivial, trivial, a34978, trivial⟩

theorem a34981 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0874.g34981 ⟨a34980, a34977, a34976, trivial⟩

theorem a34982 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34982 ⟨trivial, a34981, trivial⟩

theorem a34983 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34983 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34984 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0874.g34984 ⟨trivial, trivial, a34983, trivial⟩

theorem a34985 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0874.g34985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34986 : GoodAt (mkPar 11 4) tab11 [2, 2, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0874.g34986 ⟨a34985, trivial⟩

theorem a34987 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0874.g34987 ⟨trivial, a34986, trivial, trivial, trivial⟩

theorem a34988 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0874.g34988 ⟨trivial, trivial, trivial, trivial⟩

theorem a34989 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0874.g34989 ⟨trivial, trivial, a34988, trivial⟩

theorem a34990 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0874.g34990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34991 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34992 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34992 ⟨trivial, a34991, trivial⟩

theorem a34993 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0874.g34993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34994 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0874.g34994 ⟨a34993, a34992, trivial, a34990, trivial⟩

theorem a34995 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0874.g34995 ⟨trivial, a34994, trivial⟩

theorem a34996 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0874.g34996 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34997 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0874.g34997 ⟨a34996, a34995, a34989, a34987, trivial, a34984, trivial⟩

theorem a34998 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0874.g34998 ⟨a34997, a34982, a34971, a34965, a34957, trivial⟩

theorem a34999 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0874.g34999 ⟨a34998, a34955, a34946, trivial⟩

theorem a35000 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35000 ⟨trivial, trivial, trivial, trivial⟩

theorem a35001 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35001 ⟨trivial, a35000, trivial⟩

theorem a35002 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0875.g35002 ⟨a35001, trivial⟩

theorem a35003 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35003 ⟨trivial, trivial, trivial, trivial⟩

theorem a35004 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35004 ⟨trivial, a35003, trivial⟩

theorem a35005 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0875.g35005 ⟨trivial, a35004, trivial, trivial⟩

theorem a35006 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0875.g35006 ⟨a35005, a35002, trivial⟩

theorem a35007 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0875.g35007 ⟨trivial, trivial, trivial⟩

theorem a35008 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35008 ⟨trivial, a35007, trivial⟩

theorem a35009 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0875.g35009 ⟨trivial, a35008, trivial, trivial⟩

theorem a35010 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0875.g35010 ⟨trivial, trivial, a35009, trivial⟩

theorem a35011 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0875.g35011 ⟨trivial, trivial, trivial⟩

theorem a35012 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35012 ⟨trivial, a35011, trivial⟩

theorem a35013 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0875.g35013 ⟨trivial, a35012, trivial, trivial⟩

theorem a35014 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35014 ⟨trivial, a35013, trivial⟩

theorem a35015 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0875.g35015 ⟨trivial, a35014, a35010, trivial, trivial⟩

theorem a35016 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35017 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0875.g35017 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35018 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0875.g35018 ⟨a35017, a35016, trivial⟩

theorem a35019 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35019 ⟨trivial, a35018, trivial⟩

theorem a35020 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0875.g35020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35021 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0875.g35021 ⟨a35020, a35019, trivial, trivial, trivial⟩

theorem a35022 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35022 ⟨trivial, trivial, trivial, trivial⟩

theorem a35023 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0875.g35023 ⟨a35022, trivial, a35021, trivial⟩

theorem a35024 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0875.g35024 ⟨trivial, trivial, trivial⟩

theorem a35025 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0875.g35025 ⟨trivial, a35024, trivial, trivial⟩

theorem a35026 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0875.g35026 ⟨trivial, trivial, a35025, trivial⟩

theorem a35027 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0875.g35027 ⟨trivial, trivial, trivial⟩

theorem a35028 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35028 ⟨trivial, a35027, trivial⟩

theorem a35029 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0875.g35029 ⟨trivial, a35028, trivial, trivial, trivial⟩

theorem a35030 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0875.g35030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35031 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35031 ⟨trivial, trivial, trivial, trivial⟩

theorem a35032 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0875.g35032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35033 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0875.g35033 ⟨a35032, a35031, trivial, a35030, trivial, trivial⟩

theorem a35034 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0875.g35034 ⟨trivial, trivial, trivial, trivial⟩

theorem a35035 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0875.g35035 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35036 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0875.g35036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35037 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0875.g35037 ⟨a35036, trivial, trivial, trivial, trivial, a35035, trivial⟩

theorem a35038 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0875.g35038 ⟨a35037, a35034, a35033, trivial⟩

theorem a35039 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 4, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0875.g35039 ⟨trivial, a35038, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
