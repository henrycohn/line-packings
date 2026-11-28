module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0372
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0373
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0374
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0375
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0092

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a14880 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0372.g14880 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14881 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14881 ⟨trivial, a14880, trivial⟩

theorem a14882 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0372.g14882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14883 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0372.g14883 ⟨a14882, a14881, a14879, trivial, trivial, trivial, trivial, a14878, trivial⟩

theorem a14884 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0372.g14884 ⟨a14883, a14877, trivial, trivial, trivial⟩

theorem a14885 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14885 ⟨trivial, a14884, trivial⟩

theorem a14886 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0372.g14886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14887 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0372.g14887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14888 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14888 ⟨trivial, a14887, trivial⟩

theorem a14889 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0372.g14889 ⟨trivial, a14888, trivial, trivial, trivial, trivial⟩

theorem a14890 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14890 ⟨trivial, a14889, trivial⟩

theorem a14891 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0372.g14891 ⟨trivial, a14890, trivial, trivial, trivial, a14886, trivial⟩

theorem a14892 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0372.g14892 ⟨a14891, a14885, a14872, a14871, trivial⟩

theorem a14893 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0372.g14893 ⟨a14892, trivial⟩

theorem a14894 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0372.g14894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14895 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0372.g14895 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14896 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14896 ⟨trivial, a14895, trivial⟩

theorem a14897 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0372.g14897 ⟨trivial, a14896, trivial, a14894, trivial⟩

theorem a14898 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0372.g14898 ⟨a14897, trivial⟩

theorem a14899 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0372.g14899 ⟨a14898, a14893, trivial, a14866, trivial⟩

theorem a14900 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0372.g14900 ⟨a14899, a14855, trivial, a14787, trivial⟩

theorem a14901 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0372.g14901 ⟨a14900, trivial⟩

theorem a14902 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0372.g14902 ⟨a14901, trivial⟩

theorem a14903 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0372.g14903 ⟨trivial, trivial, trivial, trivial⟩

theorem a14904 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0372.g14904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14905 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0372.g14905 ⟨trivial, trivial, trivial, a14904, trivial⟩

theorem a14906 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0372.g14906 ⟨a14905, a14903, trivial⟩

theorem a14907 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0372.g14907 ⟨trivial, trivial, trivial, trivial⟩

theorem a14908 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0372.g14908 ⟨trivial, trivial, a14907, trivial⟩

theorem a14909 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0372.g14909 ⟨a14908, a14906, trivial⟩

theorem a14910 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14910 ⟨trivial, a14909, trivial⟩

theorem a14911 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0372.g14911 ⟨trivial, trivial, trivial⟩

theorem a14912 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0372.g14912 ⟨a14911, trivial⟩

theorem a14913 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0372.g14913 ⟨trivial, trivial, trivial, trivial⟩

theorem a14914 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0372.g14914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14915 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0372.g14915 ⟨a14914, trivial, a14913, trivial⟩

theorem a14916 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0372.g14916 ⟨trivial, a14915, trivial⟩

theorem a14917 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0372.g14917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14918 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0372.g14918 ⟨a14917, trivial⟩

theorem a14919 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0372.g14919 ⟨trivial, a14918, trivial, trivial, trivial, trivial⟩

theorem a14920 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0373.g14920 ⟨a14919, a14916, trivial, trivial, a14912, trivial⟩

theorem a14921 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0373.g14921 ⟨a14920, a14910, trivial, trivial, trivial⟩

theorem a14922 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0373.g14922 ⟨a14921, trivial⟩

theorem a14923 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0373.g14923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14924 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0373.g14924 ⟨a14923, trivial, trivial⟩

theorem a14925 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0373.g14925 ⟨trivial, trivial, trivial, trivial⟩

theorem a14926 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0373.g14926 ⟨a14925, a14924, trivial⟩

theorem a14927 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14927 ⟨trivial, a14926, trivial⟩

theorem a14928 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0373.g14928 ⟨trivial, trivial, trivial⟩

theorem a14929 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14929 ⟨trivial, a14928, trivial⟩

theorem a14930 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0373.g14930 ⟨trivial, trivial, trivial, trivial⟩

theorem a14931 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0373.g14931 ⟨trivial, trivial, a14930, trivial⟩

theorem a14932 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14932 ⟨trivial, a14931, trivial⟩

theorem a14933 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0373.g14933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14934 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0373.g14934 ⟨a14933, a14932, trivial, trivial, trivial, trivial, a14929, trivial⟩

theorem a14935 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0373.g14935 ⟨a14934, a14927, trivial, trivial⟩

theorem a14936 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14936 ⟨trivial, a14935, trivial⟩

theorem a14937 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0373.g14937 ⟨trivial, trivial, trivial⟩

theorem a14938 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0373.g14938 ⟨a14937, trivial⟩

theorem a14939 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14939 ⟨trivial, a14938, trivial⟩

theorem a14940 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0373.g14940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14941 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0373.g14941 ⟨a14940, a14939, trivial, trivial⟩

theorem a14942 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0373.g14942 ⟨trivial, trivial, trivial⟩

theorem a14943 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14943 ⟨trivial, a14942, trivial⟩

theorem a14944 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14944 ⟨trivial, a14943, trivial⟩

theorem a14945 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0373.g14945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14946 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0373.g14946 ⟨a14945, a14944, trivial, trivial, trivial⟩

theorem a14947 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14947 ⟨trivial, a14946, trivial⟩

theorem a14948 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0373.g14948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14949 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14949 ⟨trivial, a14948, trivial⟩

theorem a14950 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0373.g14950 ⟨trivial, a14949, trivial, trivial, trivial, trivial, trivial⟩

theorem a14951 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0373.g14951 ⟨a14950, a14947, trivial, trivial, trivial, a14941, trivial⟩

theorem a14952 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0373.g14952 ⟨a14951, a14936, trivial, trivial⟩

theorem a14953 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0373.g14953 ⟨a14952, a14922, trivial⟩

theorem a14954 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0373.g14954 ⟨trivial, trivial, trivial⟩

theorem a14955 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0373.g14955 ⟨a14954, trivial⟩

theorem a14956 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0373.g14956 ⟨trivial, a14955, trivial⟩

theorem a14957 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0373.g14957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14958 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0373.g14958 ⟨a14957, a14956, trivial, trivial, trivial, trivial⟩

theorem a14959 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0373.g14959 ⟨a14958, trivial, trivial⟩

theorem a14960 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0374.g14960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14961 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0374.g14961 ⟨a14960, trivial, trivial⟩

theorem a14962 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0374.g14962 ⟨trivial, trivial, trivial⟩

theorem a14963 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0374.g14963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14964 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0374.g14964 ⟨a14963, a14962, trivial, trivial⟩

theorem a14965 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14965 ⟨trivial, a14964, trivial⟩

theorem a14966 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0374.g14966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14967 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0374.g14967 ⟨a14966, a14965, trivial, trivial, a14961, trivial⟩

theorem a14968 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0374.g14968 ⟨a14967, a14959, trivial⟩

theorem a14969 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0374.g14969 ⟨trivial, trivial, trivial, trivial⟩

theorem a14970 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14970 ⟨trivial, a14969, trivial⟩

theorem a14971 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14971 ⟨trivial, a14970, trivial⟩

theorem a14972 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0374.g14972 ⟨trivial, trivial, trivial, trivial⟩

theorem a14973 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14973 ⟨trivial, a14972, trivial⟩

theorem a14974 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0374.g14974 ⟨trivial, a14973, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14975 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0374.g14975 ⟨a14974, a14971, trivial, trivial, trivial, trivial, trivial⟩

theorem a14976 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0374.g14976 ⟨a14975, trivial, trivial⟩

theorem a14977 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0374.g14977 ⟨trivial, trivial, trivial⟩

theorem a14978 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0374.g14978 ⟨trivial, trivial, trivial⟩

theorem a14979 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14979 ⟨trivial, a14978, trivial⟩

theorem a14980 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0374.g14980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14981 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0374.g14981 ⟨a14980, a14979, trivial, trivial, trivial, trivial, a14977, trivial⟩

theorem a14982 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0374.g14982 ⟨a14981, trivial, trivial⟩

theorem a14983 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14983 ⟨trivial, a14982, trivial⟩

theorem a14984 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0374.g14984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14985 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0374.g14985 ⟨a14984, trivial, trivial⟩

theorem a14986 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0374.g14986 ⟨trivial, trivial, trivial⟩

theorem a14987 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14987 ⟨trivial, a14986, trivial⟩

theorem a14988 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0374.g14988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14989 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0374.g14989 ⟨a14988, a14987, trivial, trivial⟩

theorem a14990 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14990 ⟨trivial, a14989, trivial⟩

theorem a14991 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0374.g14991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14992 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0374.g14992 ⟨a14991, a14990, trivial, trivial, a14985, trivial⟩

theorem a14993 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0374.g14993 ⟨a14992, a14983, a14976, trivial⟩

theorem a14994 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14994 ⟨trivial, a14993, trivial⟩

theorem a14995 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0374.g14995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14996 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0374.g14996 ⟨a14995, trivial, trivial⟩

theorem a14997 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0374.g14997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14998 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0374.g14998 ⟨a14997, trivial, trivial⟩

theorem a14999 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0374.g14999 ⟨trivial, a14998, trivial⟩

theorem a15000 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0375.g15000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15001 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0375.g15001 ⟨a15000, a14999, a14996, trivial⟩

theorem a15002 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0375.g15002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15003 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0375.g15003 ⟨a15002, trivial, trivial, trivial⟩

theorem a15004 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0375.g15004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15005 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0375.g15005 ⟨a15004, trivial, trivial, trivial⟩

theorem a15006 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15006 ⟨trivial, a15005, trivial⟩

theorem a15007 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0375.g15007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15008 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0375.g15008 ⟨a15007, a15006, trivial, a15003, trivial⟩

theorem a15009 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15009 ⟨trivial, a15008, trivial⟩

theorem a15010 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0375.g15010 ⟨trivial, trivial, trivial⟩

theorem a15011 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0375.g15011 ⟨trivial, a15010, trivial, trivial, trivial, trivial⟩

theorem a15012 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15012 ⟨trivial, a15011, trivial⟩

theorem a15013 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0375.g15013 ⟨trivial, a15012, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15014 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0375.g15014 ⟨a15013, a15009, trivial, trivial, trivial, trivial, a15001, trivial⟩

theorem a15015 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0375.g15015 ⟨a15014, a14994, trivial, a14968, trivial⟩

theorem a15016 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0375.g15016 ⟨a15015, a14953, trivial⟩

theorem a15017 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0375.g15017 ⟨trivial, trivial, trivial⟩

theorem a15018 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0375.g15018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15019 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0375.g15019 ⟨a15018, a15017, trivial⟩

theorem a15020 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15020 ⟨trivial, a15019, trivial⟩

theorem a15021 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0375.g15021 ⟨a15020, a15016, trivial⟩

theorem a15022 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0375.g15022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15023 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0375.g15023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15024 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0375.g15024 ⟨a15023, trivial, a15022, trivial⟩

theorem a15025 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15025 ⟨trivial, a15024, trivial⟩

theorem a15026 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15026 ⟨trivial, a15025, trivial⟩

theorem a15027 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0375.g15027 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15028 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0375.g15028 ⟨trivial, trivial, a15027, trivial⟩

theorem a15029 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15029 ⟨trivial, a15028, trivial⟩

theorem a15030 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0375.g15030 ⟨trivial, a15029, trivial, trivial, trivial, trivial, trivial⟩

theorem a15031 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0375.g15031 ⟨a15030, a15026, trivial, trivial, trivial, trivial⟩

theorem a15032 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0375.g15032 ⟨a15031, trivial⟩

theorem a15033 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0375.g15033 ⟨trivial, trivial, trivial⟩

theorem a15034 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15034 ⟨trivial, a15033, trivial⟩

theorem a15035 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0375.g15035 ⟨trivial, a15034, trivial, trivial⟩

theorem a15036 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0375.g15036 ⟨trivial, a15035, trivial⟩

theorem a15037 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0375.g15037 ⟨trivial, trivial, trivial⟩

theorem a15038 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0375.g15038 ⟨trivial, a15037, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15039 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0375.g15039 ⟨a15038, a15036, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
