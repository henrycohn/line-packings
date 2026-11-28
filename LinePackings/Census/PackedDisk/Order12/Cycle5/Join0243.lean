module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0972
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0973
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0974
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0975
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0242

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a38880 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38880 ⟨trivial, a38879, trivial⟩

theorem a38881 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38881 ⟨trivial, a38880, trivial⟩

theorem a38882 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38882 ⟨trivial, a38881, trivial⟩

theorem a38883 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0972.g38883 ⟨trivial, trivial, trivial, trivial⟩

theorem a38884 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0972.g38884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38885 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0972.g38885 ⟨a38884, a38883, trivial⟩

theorem a38886 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38886 ⟨trivial, a38885, trivial⟩

theorem a38887 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0972.g38887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0972.g38888 ⟨trivial, trivial, trivial, trivial⟩

theorem a38889 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38889 ⟨trivial, a38888, trivial⟩

theorem a38890 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38890 ⟨trivial, a38889, trivial⟩

theorem a38891 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38891 ⟨trivial, a38890, trivial⟩

theorem a38892 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 478 Block0972.g38892 ⟨trivial, trivial, trivial, a38891, trivial, trivial, trivial, trivial, a38887, trivial⟩

theorem a38893 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0972.g38893 ⟨a38892, a38886, a38882, trivial, trivial, a38876, trivial⟩

theorem a38894 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0972.g38894 ⟨a38893, trivial, trivial⟩

theorem a38895 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38895 ⟨trivial, a38894, trivial⟩

theorem a38896 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0972.g38896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38897 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0972.g38897 ⟨a38896, trivial, trivial⟩

theorem a38898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0972.g38898 ⟨trivial, trivial, trivial, trivial⟩

theorem a38899 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0972.g38899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0972.g38900 ⟨a38899, a38898, trivial⟩

theorem a38901 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38901 ⟨trivial, a38900, trivial⟩

theorem a38902 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0972.g38902 ⟨trivial, trivial, trivial, trivial⟩

theorem a38903 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38903 ⟨trivial, a38902, trivial⟩

theorem a38904 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0972.g38904 ⟨trivial, a38903, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38905 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0972.g38905 ⟨a38904, a38901, trivial, trivial⟩

theorem a38906 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38906 ⟨trivial, a38905, trivial⟩

theorem a38907 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0972.g38907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38908 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38908 ⟨trivial, a38907, trivial⟩

theorem a38909 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0972.g38909 ⟨trivial, a38908, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38910 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0972.g38910 ⟨a38909, a38906, trivial, trivial, trivial, a38897, trivial⟩

theorem a38911 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0972.g38911 ⟨a38910, a38895, a38874, trivial⟩

theorem a38912 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0972.g38912 ⟨trivial, trivial, trivial, trivial⟩

theorem a38913 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38913 ⟨trivial, a38912, trivial⟩

theorem a38914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0972.g38914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38915 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0972.g38915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0972.g38916 ⟨a38915, a38914, trivial⟩

theorem a38917 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38917 ⟨trivial, a38916, trivial⟩

theorem a38918 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38918 ⟨trivial, a38917, trivial⟩

theorem a38919 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0972.g38919 ⟨trivial, a38918, trivial⟩

theorem a38920 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0973.g38920 ⟨trivial, trivial, trivial, trivial⟩

theorem a38921 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0973.g38921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38922 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0973.g38922 ⟨a38921, a38920, trivial⟩

theorem a38923 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38923 ⟨trivial, a38922, trivial⟩

theorem a38924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0973.g38924 ⟨trivial, trivial, trivial, trivial⟩

theorem a38925 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0973.g38925 ⟨a38924, trivial⟩

theorem a38926 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38926 ⟨trivial, a38925, trivial⟩

theorem a38927 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38927 ⟨trivial, a38926, trivial⟩

theorem a38928 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0973.g38928 ⟨trivial, trivial, trivial, trivial⟩

theorem a38929 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38929 ⟨trivial, a38928, trivial⟩

theorem a38930 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 175 Block0973.g38930 ⟨trivial, a38929, trivial, a38927, trivial, trivial, trivial, trivial, trivial⟩

theorem a38931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0973.g38931 ⟨a38930, a38923, a38919, trivial, trivial, a38913, trivial⟩

theorem a38932 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0973.g38932 ⟨a38931, trivial, trivial⟩

theorem a38933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0973.g38933 ⟨trivial, trivial, trivial, trivial⟩

theorem a38934 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0973.g38934 ⟨trivial, trivial, trivial⟩

theorem a38935 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38935 ⟨trivial, a38934, trivial⟩

theorem a38936 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38936 ⟨trivial, a38935, trivial⟩

theorem a38937 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38937 ⟨trivial, a38936, trivial⟩

theorem a38938 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0973.g38938 ⟨trivial, trivial, trivial⟩

theorem a38939 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0973.g38939 ⟨a38938, trivial⟩

theorem a38940 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0973.g38940 ⟨trivial, trivial, trivial⟩

theorem a38941 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38941 ⟨trivial, a38940, trivial⟩

theorem a38942 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 479 Block0973.g38942 ⟨trivial, trivial, trivial, a38941, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38943 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0973.g38943 ⟨a38942, a38939, a38937, trivial, trivial, a38933, trivial⟩

theorem a38944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0973.g38944 ⟨a38943, trivial, trivial⟩

theorem a38945 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38945 ⟨trivial, a38944, trivial⟩

theorem a38946 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0973.g38946 ⟨trivial, trivial, trivial, trivial⟩

theorem a38947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38947 ⟨trivial, a38946, trivial⟩

theorem a38948 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38948 ⟨trivial, a38947, trivial⟩

theorem a38949 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0973.g38949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38950 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0973.g38950 ⟨a38949, a38948, trivial, trivial⟩

theorem a38951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0973.g38951 ⟨trivial, trivial, trivial⟩

theorem a38952 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38952 ⟨trivial, a38951, trivial⟩

theorem a38953 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0973.g38953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38954 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0973.g38954 ⟨a38953, a38952, trivial, trivial⟩

theorem a38955 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0973.g38955 ⟨trivial, a38954, trivial⟩

theorem a38956 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0973.g38956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38957 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0973.g38957 ⟨a38956, a38955, trivial, trivial, trivial, a38950, trivial⟩

theorem a38958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0973.g38958 ⟨a38957, a38945, a38932, trivial⟩

theorem a38959 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0973.g38959 ⟨trivial, trivial, trivial, trivial⟩

theorem a38960 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38960 ⟨trivial, a38959, trivial⟩

theorem a38961 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0974.g38961 ⟨a38960, a38958, trivial⟩

theorem a38962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0974.g38962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38963 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0974.g38963 ⟨a38962, trivial, trivial⟩

theorem a38964 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0974.g38964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38965 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0974.g38965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38966 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0974.g38966 ⟨a38965, trivial, trivial⟩

theorem a38967 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38967 ⟨trivial, a38966, trivial⟩

theorem a38968 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0974.g38968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38969 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0974.g38969 ⟨a38968, a38967, a38964, a38963, trivial⟩

theorem a38970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0974.g38970 ⟨trivial, trivial, trivial, trivial⟩

theorem a38971 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0974.g38971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38972 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0974.g38972 ⟨a38971, a38970, trivial⟩

theorem a38973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38973 ⟨trivial, a38972, trivial⟩

theorem a38974 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0974.g38974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38975 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0974.g38975 ⟨a38974, a38973, trivial, trivial⟩

theorem a38976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0974.g38976 ⟨trivial, trivial, trivial, trivial⟩

theorem a38977 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0974.g38977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0974.g38978 ⟨a38977, a38976, trivial⟩

theorem a38979 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38979 ⟨trivial, a38978, trivial⟩

theorem a38980 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0974.g38980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38981 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0974.g38981 ⟨a38980, a38979, trivial, trivial⟩

theorem a38982 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38982 ⟨trivial, a38981, trivial⟩

theorem a38983 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0974.g38983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38984 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0974.g38984 ⟨a38983, a38982, trivial, a38975, trivial⟩

theorem a38985 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38985 ⟨trivial, a38984, trivial⟩

theorem a38986 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0974.g38986 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38987 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0974.g38987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38988 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0974.g38988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38989 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38989 ⟨trivial, a38988, trivial⟩

theorem a38990 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0974.g38990 ⟨trivial, a38989, trivial, trivial, a38987, trivial⟩

theorem a38991 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38991 ⟨trivial, a38990, trivial⟩

theorem a38992 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0974.g38992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38993 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0974.g38993 ⟨a38992, a38991, trivial, trivial, trivial, trivial, trivial, a38986, trivial⟩

theorem a38994 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0974.g38994 ⟨a38993, a38985, trivial, trivial, trivial, a38969, trivial⟩

theorem a38995 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0974.g38995 ⟨a38994, a38961, a38911, trivial⟩

theorem a38996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0974.g38996 ⟨trivial, trivial, trivial, trivial⟩

theorem a38997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0974.g38997 ⟨trivial, trivial, trivial, trivial⟩

theorem a38998 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0974.g38998 ⟨trivial, a38997, trivial⟩

theorem a38999 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0974.g38999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39000 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0975.g39000 ⟨a38999, a38998, a38996, trivial⟩

theorem a39001 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0975.g39001 ⟨trivial, a39000, trivial⟩

theorem a39002 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0975.g39002 ⟨a39001, a38995, trivial⟩

theorem a39003 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0975.g39003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39004 ⟨a39003, trivial, trivial⟩

theorem a39005 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0975.g39005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39006 ⟨a39005, trivial, trivial⟩

theorem a39007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0975.g39007 ⟨trivial, a39006, trivial⟩

theorem a39008 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0975.g39008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39009 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0975.g39009 ⟨a39008, a39007, a39004, trivial⟩

theorem a39010 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0975.g39010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39011 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39011 ⟨a39010, trivial, trivial⟩

theorem a39012 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0975.g39012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39013 ⟨a39012, trivial, trivial⟩

theorem a39014 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0975.g39014 ⟨trivial, a39013, trivial⟩

theorem a39015 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0975.g39015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39016 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0975.g39016 ⟨a39015, a39014, a39011, trivial⟩

theorem a39017 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0975.g39017 ⟨trivial, a39016, trivial⟩

theorem a39018 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0975.g39018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39019 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0975.g39019 ⟨trivial, a39018, trivial⟩

theorem a39020 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0975.g39020 ⟨trivial, a39019, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39021 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0975.g39021 ⟨a39020, a39017, trivial, a39009, trivial⟩

theorem a39022 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0975.g39022 ⟨trivial, trivial, trivial, trivial⟩

theorem a39023 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0975.g39023 ⟨trivial, trivial, trivial, trivial⟩

theorem a39024 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0975.g39024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39025 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0975.g39025 ⟨a39024, trivial, a39023, trivial⟩

theorem a39026 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0975.g39026 ⟨trivial, trivial, trivial, trivial⟩

theorem a39027 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0975.g39027 ⟨a39026, trivial, a39025, trivial⟩

theorem a39028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0975.g39028 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39029 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39029 ⟨a39028, trivial, trivial⟩

theorem a39030 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0975.g39030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39031 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39031 ⟨a39030, trivial, trivial⟩

theorem a39032 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0975.g39032 ⟨trivial, a39031, trivial⟩

theorem a39033 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0975.g39033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39034 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0975.g39034 ⟨a39033, a39032, trivial, a39029, trivial⟩

theorem a39035 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0975.g39035 ⟨trivial, trivial, trivial, trivial⟩

theorem a39036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0975.g39036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39037 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0975.g39037 ⟨a39036, trivial, trivial⟩

theorem a39038 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0975.g39038 ⟨trivial, trivial, trivial, trivial⟩

theorem a39039 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0975.g39039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
