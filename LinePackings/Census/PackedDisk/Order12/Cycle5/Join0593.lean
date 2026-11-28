module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2372
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2373
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2374
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2375
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0592

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a94880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2372.g94880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94881 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94881 ⟨a94880, trivial, trivial⟩

theorem a94882 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94882 ⟨trivial, a94881, trivial⟩

theorem a94883 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94883 ⟨trivial, a94882, trivial⟩

theorem a94884 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2372.g94884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94885 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2372.g94885 ⟨a94884, a94883, trivial, trivial, trivial⟩

theorem a94886 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94886 ⟨a94885, trivial, trivial⟩

theorem a94887 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94888 ⟨a94887, trivial, trivial⟩

theorem a94889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2372.g94889 ⟨trivial, trivial, trivial⟩

theorem a94890 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94890 ⟨trivial, a94889, trivial⟩

theorem a94891 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2372.g94891 ⟨trivial, a94890, trivial, trivial⟩

theorem a94892 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94892 ⟨trivial, a94891, trivial⟩

theorem a94893 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94893 ⟨trivial, a94892, trivial⟩

theorem a94894 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94895 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94895 ⟨a94894, trivial, trivial⟩

theorem a94896 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94896 ⟨trivial, a94895, trivial⟩

theorem a94897 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2372.g94898 ⟨a94897, a94896, a94893, trivial, trivial, a94888, trivial⟩

theorem a94899 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2372.g94899 ⟨a94898, a94886, trivial⟩

theorem a94900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2372.g94900 ⟨trivial, trivial, trivial, trivial⟩

theorem a94901 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2372.g94901 ⟨trivial, trivial, trivial, trivial⟩

theorem a94902 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94902 ⟨trivial, a94901, trivial⟩

theorem a94903 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94904 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2372.g94904 ⟨a94903, a94902, trivial, trivial, a94900, trivial⟩

theorem a94905 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2372.g94905 ⟨a94904, a94899, trivial⟩

theorem a94906 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94906 ⟨trivial, a94905, trivial⟩

theorem a94907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2372.g94907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94908 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94908 ⟨a94907, trivial, trivial⟩

theorem a94909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94910 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2372.g94910 ⟨a94909, a94908, trivial⟩

theorem a94911 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94912 ⟨a94911, trivial, trivial⟩

theorem a94913 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2372.g94913 ⟨trivial, a94912, trivial⟩

theorem a94914 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2372.g94914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94915 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2372.g94915 ⟨a94914, a94913, a94910, trivial⟩

theorem a94916 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2372.g94916 ⟨trivial, trivial, trivial⟩

theorem a94917 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2372.g94917 ⟨trivial, trivial, a94916, trivial⟩

theorem a94918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2372.g94918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2372.g94919 ⟨a94918, trivial, trivial⟩

theorem a94920 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2373.g94920 ⟨trivial, trivial, trivial⟩

theorem a94921 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2373.g94921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2373.g94922 ⟨a94921, a94920, trivial⟩

theorem a94923 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94923 ⟨trivial, a94922, trivial⟩

theorem a94924 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2373.g94924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94925 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2373.g94925 ⟨a94924, a94923, a94919, trivial⟩

theorem a94926 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2373.g94926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94927 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2373.g94927 ⟨a94926, trivial, trivial⟩

theorem a94928 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94928 ⟨trivial, a94927, trivial⟩

theorem a94929 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2373.g94929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2373.g94930 ⟨a94929, a94928, trivial, trivial⟩

theorem a94931 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94931 ⟨trivial, a94930, trivial⟩

theorem a94932 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2373.g94932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94933 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2373.g94933 ⟨a94932, a94931, a94925, trivial⟩

theorem a94934 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94934 ⟨trivial, a94933, trivial⟩

theorem a94935 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2373.g94935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94936 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2373.g94936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94937 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94937 ⟨trivial, a94936, trivial⟩

theorem a94938 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2373.g94938 ⟨trivial, a94937, trivial, trivial, trivial, trivial, trivial, a94935, trivial⟩

theorem a94939 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2373.g94939 ⟨a94938, a94934, a94917, trivial, trivial, a94915, trivial⟩

theorem a94940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2373.g94940 ⟨a94939, a94906, a94879, trivial⟩

theorem a94941 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2373.g94941 ⟨a94940, trivial⟩

theorem a94942 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2373.g94942 ⟨a94941, a94848, trivial⟩

theorem a94943 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2373.g94943 ⟨trivial, trivial, trivial, trivial⟩

theorem a94944 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2373.g94944 ⟨trivial, trivial, trivial⟩

theorem a94945 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2373.g94945 ⟨a94944, trivial⟩

theorem a94946 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2373.g94946 ⟨trivial, a94945, trivial, trivial, trivial⟩

theorem a94947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2373.g94947 ⟨a94946, trivial, a94943, trivial⟩

theorem a94948 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2373.g94948 ⟨a94947, trivial⟩

theorem a94949 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2373.g94949 ⟨trivial, trivial, trivial, trivial⟩

theorem a94950 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2373.g94950 ⟨trivial, trivial, trivial, trivial⟩

theorem a94951 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94951 ⟨trivial, a94950, trivial⟩

theorem a94952 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2373.g94952 ⟨trivial, trivial, trivial, trivial⟩

theorem a94953 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2373.g94953 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94954 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94954 ⟨trivial, a94953, trivial⟩

theorem a94955 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94955 ⟨trivial, a94954, trivial⟩

theorem a94956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2373.g94956 ⟨trivial, a94955, trivial, trivial, trivial, trivial, a94952, trivial⟩

theorem a94957 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2373.g94957 ⟨a94956, a94951, trivial⟩

theorem a94958 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2373.g94958 ⟨trivial, a94957, trivial⟩

theorem a94959 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2373.g94959 ⟨trivial, trivial, trivial, trivial⟩

theorem a94960 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94960 ⟨trivial, a94959, trivial⟩

theorem a94961 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2374.g94961 ⟨trivial, a94960, trivial, trivial, trivial, trivial, trivial⟩

theorem a94962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2374.g94962 ⟨a94961, a94958, a94949, trivial, trivial⟩

theorem a94963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2374.g94963 ⟨a94962, a94948, trivial⟩

theorem a94964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2374.g94964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2374.g94965 ⟨a94964, trivial, trivial⟩

theorem a94966 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2374.g94966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2374.g94967 ⟨a94966, trivial, trivial⟩

theorem a94968 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94968 ⟨trivial, a94967, trivial⟩

theorem a94969 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2374.g94969 ⟨trivial, a94968, trivial, trivial⟩

theorem a94970 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94970 ⟨trivial, a94969, trivial⟩

theorem a94971 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2374.g94971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94972 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94972 ⟨trivial, a94971, trivial⟩

theorem a94973 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2374.g94973 ⟨trivial, a94972, trivial, trivial, trivial, trivial, trivial⟩

theorem a94974 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2374.g94974 ⟨a94973, a94970, trivial, trivial, a94965, trivial⟩

theorem a94975 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2374.g94975 ⟨a94974, a94963, trivial⟩

theorem a94976 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2374.g94976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94977 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2374.g94977 ⟨a94976, trivial, trivial⟩

theorem a94978 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94978 ⟨trivial, a94977, trivial⟩

theorem a94979 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94979 ⟨trivial, a94978, trivial⟩

theorem a94980 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2374.g94980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94981 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2374.g94981 ⟨a94980, a94979, trivial, trivial, trivial⟩

theorem a94982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2374.g94982 ⟨a94981, trivial, trivial⟩

theorem a94983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2374.g94983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2374.g94984 ⟨a94983, trivial, trivial⟩

theorem a94985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2374.g94985 ⟨trivial, trivial, trivial⟩

theorem a94986 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94986 ⟨trivial, a94985, trivial⟩

theorem a94987 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2374.g94987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94988 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2374.g94988 ⟨a94987, a94986, trivial, trivial⟩

theorem a94989 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94989 ⟨trivial, a94988, trivial⟩

theorem a94990 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94990 ⟨trivial, a94989, trivial⟩

theorem a94991 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2374.g94991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94992 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2374.g94992 ⟨a94991, trivial, trivial⟩

theorem a94993 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2374.g94993 ⟨trivial, a94992, trivial⟩

theorem a94994 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2374.g94994 ⟨trivial, trivial, trivial⟩

theorem a94995 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2374.g94995 ⟨trivial, trivial, a94994, trivial, trivial, trivial, trivial, trivial⟩

theorem a94996 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2374.g94996 ⟨a94995, a94993, a94990, trivial, trivial, a94984, trivial⟩

theorem a94997 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2374.g94997 ⟨a94996, a94982, trivial⟩

theorem a94998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2374.g94998 ⟨trivial, trivial, trivial, trivial⟩

theorem a94999 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2374.g94999 ⟨trivial, trivial, trivial, trivial⟩

theorem a95000 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95000 ⟨trivial, a94999, trivial⟩

theorem a95001 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2375.g95001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95002 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2375.g95002 ⟨a95001, a95000, trivial, trivial, a94998, trivial⟩

theorem a95003 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2375.g95003 ⟨a95002, a94997, trivial⟩

theorem a95004 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95004 ⟨trivial, a95003, trivial⟩

theorem a95005 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2375.g95005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95006 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2375.g95006 ⟨a95005, trivial, trivial⟩

theorem a95007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2375.g95007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95008 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2375.g95008 ⟨a95007, a95006, trivial⟩

theorem a95009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2375.g95009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2375.g95010 ⟨a95009, trivial, trivial⟩

theorem a95011 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95011 ⟨trivial, a95010, trivial⟩

theorem a95012 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2375.g95012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2375.g95013 ⟨a95012, a95011, a95008, trivial⟩

theorem a95014 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2375.g95014 ⟨trivial, trivial, trivial⟩

theorem a95015 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2375.g95015 ⟨trivial, trivial, a95014, trivial⟩

theorem a95016 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2375.g95016 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95017 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2375.g95017 ⟨a95016, trivial, trivial⟩

theorem a95018 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2375.g95018 ⟨trivial, trivial, trivial⟩

theorem a95019 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2375.g95019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2375.g95020 ⟨a95019, a95018, trivial⟩

theorem a95021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95021 ⟨trivial, a95020, trivial⟩

theorem a95022 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2375.g95022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95023 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2375.g95023 ⟨a95022, a95021, a95017, trivial⟩

theorem a95024 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2375.g95024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95025 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2375.g95025 ⟨a95024, trivial, trivial⟩

theorem a95026 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95026 ⟨trivial, a95025, trivial⟩

theorem a95027 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2375.g95027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2375.g95028 ⟨a95027, a95026, trivial, trivial⟩

theorem a95029 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95029 ⟨trivial, a95028, trivial⟩

theorem a95030 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2375.g95030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95031 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2375.g95031 ⟨a95030, a95029, a95023, trivial⟩

theorem a95032 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95032 ⟨trivial, a95031, trivial⟩

theorem a95033 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2375.g95033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95034 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2375.g95034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95035 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2375.g95035 ⟨trivial, trivial, trivial, a95034, trivial⟩

theorem a95036 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2375.g95036 ⟨trivial, a95035, trivial⟩

theorem a95037 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2375.g95037 ⟨trivial, a95036, trivial, trivial, trivial, trivial, trivial, a95033, trivial⟩

theorem a95038 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2375.g95038 ⟨a95037, a95032, a95015, trivial, trivial, a95013, trivial⟩

theorem a95039 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2375.g95039 ⟨a95038, a95004, a94975, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
