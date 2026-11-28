module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0624
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0625
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0626
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0627
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0155

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a24960 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0624.g24960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24961 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0624.g24961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24960, trivial⟩

theorem a24962 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0624.g24962 ⟨a24961, a24959, trivial, trivial, trivial, a24957, trivial⟩

theorem a24963 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0624.g24963 ⟨trivial, trivial, trivial, trivial⟩

theorem a24964 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24964 ⟨trivial, a24963, trivial⟩

theorem a24965 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0624.g24965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24966 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0624.g24966 ⟨a24965, a24964, trivial, trivial, trivial⟩

theorem a24967 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24967 ⟨trivial, a24966, trivial⟩

theorem a24968 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0624.g24968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24969 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0624.g24969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24970 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24970 ⟨trivial, a24969, trivial⟩

theorem a24971 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0624.g24971 ⟨trivial, a24970, trivial, trivial, trivial, trivial, a24968, trivial⟩

theorem a24972 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0624.g24972 ⟨a24971, a24967, a24962, trivial⟩

theorem a24973 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0624.g24973 ⟨trivial, trivial, trivial, trivial⟩

theorem a24974 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0624.g24974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24975 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0624.g24975 ⟨a24974, trivial, trivial, trivial, trivial, a24973, trivial⟩

theorem a24976 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0624.g24976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24977 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0624.g24977 ⟨a24976, trivial, trivial, trivial, trivial, trivial⟩

theorem a24978 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24978 ⟨trivial, a24977, trivial⟩

theorem a24979 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0624.g24979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24980 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0624.g24980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24979, trivial⟩

theorem a24981 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0624.g24981 ⟨a24980, a24978, trivial, a24975, trivial⟩

theorem a24982 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24982 ⟨trivial, a24981, trivial⟩

theorem a24983 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0624.g24983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24984 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0624.g24984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24985 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24985 ⟨trivial, a24984, trivial⟩

theorem a24986 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0624.g24986 ⟨trivial, a24985, trivial, a24983, trivial⟩

theorem a24987 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0624.g24987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24988 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0624.g24988 ⟨trivial, trivial, trivial, trivial, a24987, trivial⟩

theorem a24989 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24989 ⟨trivial, a24988, trivial⟩

theorem a24990 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0624.g24990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24991 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0624.g24991 ⟨a24990, a24989, trivial, trivial, trivial, a24986, trivial⟩

theorem a24992 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0624.g24992 ⟨a24991, a24982, trivial, trivial, trivial, a24972, trivial⟩

theorem a24993 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0624.g24993 ⟨a24992, a24954, a24920, a24919, trivial, trivial⟩

theorem a24994 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0624.g24994 ⟨a24993, a24916, trivial, trivial⟩

theorem a24995 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0624.g24995 ⟨trivial, trivial, trivial, trivial⟩

theorem a24996 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24996 ⟨trivial, a24995, trivial⟩

theorem a24997 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24997 ⟨trivial, a24996, trivial⟩

theorem a24998 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0624.g24998 ⟨trivial, a24997, trivial⟩

theorem a24999 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0624.g24999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25000 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0625.g25000 ⟨a24999, a24998, trivial, trivial, trivial, trivial⟩

theorem a25001 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0625.g25001 ⟨a25000, trivial, trivial, trivial⟩

theorem a25002 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0625.g25002 ⟨trivial, trivial, trivial, trivial⟩

theorem a25003 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25003 ⟨trivial, a25002, trivial⟩

theorem a25004 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0625.g25004 ⟨trivial, trivial, trivial⟩

theorem a25005 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25005 ⟨trivial, a25004, trivial⟩

theorem a25006 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25007 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0625.g25007 ⟨a25006, a25005, trivial, trivial, trivial, a25003, trivial⟩

theorem a25008 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25009 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0625.g25009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25008, trivial⟩

theorem a25010 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0625.g25010 ⟨a25009, a25007, trivial⟩

theorem a25011 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0625.g25011 ⟨trivial, trivial, trivial⟩

theorem a25012 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0625.g25012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25013 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25013 ⟨trivial, a25012, trivial⟩

theorem a25014 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0625.g25014 ⟨trivial, trivial, trivial⟩

theorem a25015 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25015 ⟨trivial, a25014, trivial⟩

theorem a25016 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25017 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0625.g25017 ⟨a25016, a25015, trivial, trivial, trivial, a25013, trivial⟩

theorem a25018 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25019 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0625.g25019 ⟨a25018, trivial, trivial, trivial, trivial⟩

theorem a25020 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25020 ⟨trivial, a25019, trivial⟩

theorem a25021 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25022 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0625.g25022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25021, trivial⟩

theorem a25023 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0625.g25023 ⟨a25022, a25020, a25017, trivial⟩

theorem a25024 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25024 ⟨trivial, a25023, trivial⟩

theorem a25025 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25026 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0625.g25026 ⟨trivial, trivial, a25025, trivial⟩

theorem a25027 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25028 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0625.g25028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25029 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25029 ⟨trivial, a25028, trivial⟩

theorem a25030 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0625.g25030 ⟨trivial, a25029, trivial, a25027, trivial⟩

theorem a25031 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25031 ⟨trivial, a25030, trivial⟩

theorem a25032 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0625.g25032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25033 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0625.g25033 ⟨a25032, a25031, trivial, trivial, trivial, trivial, trivial, a25026, trivial⟩

theorem a25034 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0625.g25034 ⟨a25033, a25024, a25011, trivial, trivial, trivial, a25010, trivial⟩

theorem a25035 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0625.g25035 ⟨a25034, a25001, trivial, trivial⟩

theorem a25036 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0625.g25036 ⟨trivial, trivial, trivial⟩

theorem a25037 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0625.g25037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25038 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0625.g25038 ⟨a25037, a25036, trivial, trivial⟩

theorem a25039 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0625.g25039 ⟨trivial, a25038, trivial⟩

theorem a25040 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0626.g25040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25041 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0626.g25041 ⟨a25040, a25039, trivial, trivial⟩

theorem a25042 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0626.g25042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25043 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0626.g25043 ⟨a25042, trivial, trivial, trivial, trivial⟩

theorem a25044 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0626.g25044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25045 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25045 ⟨trivial, a25044, trivial⟩

theorem a25046 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0626.g25046 ⟨trivial, trivial, trivial⟩

theorem a25047 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25047 ⟨trivial, a25046, trivial⟩

theorem a25048 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25049 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0626.g25049 ⟨a25048, a25047, trivial, trivial, trivial, a25045, trivial⟩

theorem a25050 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25051 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0626.g25051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25050, trivial⟩

theorem a25052 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0626.g25052 ⟨a25051, a25049, trivial⟩

theorem a25053 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25053 ⟨trivial, a25052, trivial⟩

theorem a25054 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25055 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25055 ⟨trivial, a25054, trivial⟩

theorem a25056 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25057 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0626.g25057 ⟨trivial, trivial, a25056, trivial⟩

theorem a25058 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25058 ⟨trivial, a25057, trivial⟩

theorem a25059 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0626.g25059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25060 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0626.g25060 ⟨a25059, a25058, trivial, trivial, trivial, trivial, trivial, a25055, trivial⟩

theorem a25061 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0626.g25061 ⟨a25060, a25053, a25043, trivial, trivial⟩

theorem a25062 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0626.g25062 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25063 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25063 ⟨trivial, a25062, trivial⟩

theorem a25064 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0626.g25064 ⟨trivial, a25063, trivial, trivial⟩

theorem a25065 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0626.g25065 ⟨trivial, trivial, trivial, trivial⟩

theorem a25066 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0626.g25066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25067 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0626.g25067 ⟨a25066, trivial, trivial, trivial, trivial, a25065, trivial⟩

theorem a25068 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25069 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0626.g25069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25068, trivial⟩

theorem a25070 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0626.g25070 ⟨a25069, trivial, a25067, trivial⟩

theorem a25071 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25071 ⟨trivial, a25070, trivial⟩

theorem a25072 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25073 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0626.g25073 ⟨trivial, trivial, a25072, trivial⟩

theorem a25074 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25075 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0626.g25075 ⟨trivial, trivial, trivial, a25074, trivial⟩

theorem a25076 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0626.g25076 ⟨trivial, a25075, trivial⟩

theorem a25077 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0626.g25077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25078 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0626.g25078 ⟨a25077, a25076, trivial, trivial, trivial, trivial, trivial, a25073, trivial⟩

theorem a25079 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0626.g25079 ⟨a25078, a25071, trivial, trivial, trivial, trivial⟩

theorem a25080 : GoodAt (mkPar 11 4) tab11 [1, 5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0627.g25080 ⟨trivial, trivial, trivial⟩

theorem a25081 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0627.g25081 ⟨a25080, a25079, trivial⟩

theorem a25082 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0627.g25082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25083 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0627.g25083 ⟨trivial, trivial, a25082, trivial⟩

theorem a25084 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25084 ⟨trivial, a25083, trivial⟩

theorem a25085 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0627.g25085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25086 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0627.g25086 ⟨a25085, a25084, trivial, trivial, trivial, trivial⟩

theorem a25087 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0627.g25087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25088 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0627.g25088 ⟨trivial, trivial, trivial, a25087, trivial⟩

theorem a25089 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25089 ⟨trivial, a25088, trivial⟩

theorem a25090 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0627.g25090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25091 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0627.g25091 ⟨a25090, a25089, trivial, trivial, trivial, trivial, trivial⟩

theorem a25092 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25092 ⟨trivial, a25091, trivial⟩

theorem a25093 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0627.g25093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25094 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0627.g25094 ⟨a25093, a25092, trivial, trivial, trivial, trivial, a25086, trivial⟩

theorem a25095 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0627.g25095 ⟨a25094, a25081, trivial, a25064, trivial, trivial, a25061, trivial⟩

theorem a25096 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0627.g25096 ⟨a25095, a25041, trivial, a25035, trivial⟩

theorem a25097 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0627.g25097 ⟨a25096, a24994, trivial⟩

theorem a25098 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0627.g25098 ⟨trivial, trivial, trivial, trivial⟩

theorem a25099 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0627.g25099 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25100 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0627.g25100 ⟨trivial, trivial, a25099, trivial⟩

theorem a25101 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25101 ⟨trivial, a25100, trivial⟩

theorem a25102 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0627.g25102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25103 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0627.g25103 ⟨a25102, a25101, trivial, trivial, trivial, trivial⟩

theorem a25104 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0627.g25104 ⟨a25103, a25098, trivial, trivial⟩

theorem a25105 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0627.g25105 ⟨trivial, trivial, trivial, trivial⟩

theorem a25106 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0627.g25106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25107 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0627.g25107 ⟨a25106, trivial, trivial, a25105, trivial⟩

theorem a25108 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0627.g25108 ⟨a25107, a25104, trivial⟩

theorem a25109 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25109 ⟨trivial, a25108, trivial⟩

theorem a25110 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0627.g25110 ⟨a25109, a25097, trivial⟩

theorem a25111 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0627.g25111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25112 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0627.g25112 ⟨a25111, trivial, trivial⟩

theorem a25113 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0627.g25113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25114 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0627.g25114 ⟨a25113, trivial, trivial, trivial⟩

theorem a25115 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25115 ⟨trivial, a25114, trivial⟩

theorem a25116 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25116 ⟨trivial, a25115, trivial⟩

theorem a25117 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0627.g25117 ⟨trivial, a25116, trivial⟩

theorem a25118 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0627.g25118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25119 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0627.g25119 ⟨a25118, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
