module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2024
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2025
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2026
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2027
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0505

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a80960 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2024.g80960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80961 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 190 Block2024.g80961 ⟨a80960, trivial, a80959, trivial, trivial, trivial, trivial, trivial, a80955, trivial⟩

theorem a80962 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2024.g80962 ⟨a80961, a80953, a80951, a80945, trivial, trivial, a80942, trivial⟩

theorem a80963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2024.g80963 ⟨a80962, trivial, trivial⟩

theorem a80964 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80964 ⟨trivial, a80963, trivial⟩

theorem a80965 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2024.g80965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80966 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2024.g80966 ⟨a80965, trivial, trivial, trivial⟩

theorem a80967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2024.g80967 ⟨trivial, trivial, trivial⟩

theorem a80968 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80968 ⟨trivial, a80967, trivial⟩

theorem a80969 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2024.g80969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80970 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2024.g80970 ⟨a80969, a80968, trivial, trivial⟩

theorem a80971 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80971 ⟨trivial, a80970, trivial⟩

theorem a80972 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80972 ⟨trivial, a80971, trivial⟩

theorem a80973 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2024.g80973 ⟨trivial, trivial, trivial⟩

theorem a80974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80974 ⟨trivial, a80973, trivial⟩

theorem a80975 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80975 ⟨trivial, a80974, trivial⟩

theorem a80976 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2024.g80976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80977 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2024.g80977 ⟨a80976, a80975, trivial, trivial⟩

theorem a80978 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80978 ⟨trivial, a80977, trivial⟩

theorem a80979 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2024.g80979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80980 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2024.g80980 ⟨a80979, a80978, a80972, trivial, trivial, trivial, a80966, trivial⟩

theorem a80981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2024.g80981 ⟨a80980, a80964, a80935, trivial, trivial⟩

theorem a80982 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2024.g80982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80983 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80983 ⟨trivial, a80982, trivial⟩

theorem a80984 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2024.g80984 ⟨a80983, a80981, trivial⟩

theorem a80985 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2024.g80985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80986 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2024.g80986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80987 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2024.g80987 ⟨a80986, trivial, trivial⟩

theorem a80988 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80988 ⟨trivial, a80987, trivial⟩

theorem a80989 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2024.g80989 ⟨trivial, a80988, trivial, trivial, trivial⟩

theorem a80990 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 3, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2024.g80990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80991 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2024.g80991 ⟨a80990, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80992 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2024.g80992 ⟨a80991, trivial, trivial⟩

theorem a80993 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2024.g80993 ⟨trivial, a80992, trivial⟩

theorem a80994 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2024.g80994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2024.g80995 ⟨a80994, a80993, a80989, a80985, trivial, trivial⟩

theorem a80996 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2024.g80996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80997 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2024.g80997 ⟨trivial, trivial, a80996, trivial⟩

theorem a80998 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2024.g80998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80999 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2024.g80999 ⟨a80998, trivial, trivial, trivial⟩

theorem a81000 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81000 ⟨trivial, a80999, trivial⟩

theorem a81001 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2025.g81001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81002 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2025.g81002 ⟨a81001, a81000, trivial, trivial, trivial, trivial⟩

theorem a81003 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81003 ⟨trivial, a81002, trivial⟩

theorem a81004 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2025.g81004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81005 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2025.g81005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81006 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81006 ⟨trivial, a81005, trivial⟩

theorem a81007 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2025.g81007 ⟨trivial, a81006, trivial, trivial, trivial, trivial, trivial, a81004, trivial⟩

theorem a81008 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2025.g81008 ⟨a81007, a81003, a80997, trivial, trivial, a80995, trivial⟩

theorem a81009 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2025.g81009 ⟨a81008, a80984, a80920, trivial⟩

theorem a81010 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2025.g81010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81011 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2025.g81011 ⟨a81010, trivial, trivial⟩

theorem a81012 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81012 ⟨trivial, a81011, trivial⟩

theorem a81013 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2025.g81013 ⟨trivial, a81012, trivial, trivial, trivial⟩

theorem a81014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2025.g81014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81015 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81015 ⟨trivial, a81014, trivial⟩

theorem a81016 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2025.g81016 ⟨trivial, a81015, a81013, trivial⟩

theorem a81017 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81017 ⟨trivial, a81016, trivial⟩

theorem a81018 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2025.g81018 ⟨a81017, a81009, trivial⟩

theorem a81019 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2025.g81019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81020 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2025.g81020 ⟨a81019, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81021 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2025.g81021 ⟨a81020, trivial, trivial⟩

theorem a81022 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81022 ⟨trivial, a81021, trivial⟩

theorem a81023 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2025.g81023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81024 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2025.g81024 ⟨a81023, a81022, trivial, trivial, trivial⟩

theorem a81025 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2025.g81025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81026 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2025.g81026 ⟨a81025, trivial, trivial⟩

theorem a81027 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81027 ⟨trivial, a81026, trivial⟩

theorem a81028 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2025.g81028 ⟨trivial, a81027, trivial, trivial⟩

theorem a81029 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2025.g81029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81030 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2025.g81030 ⟨a81029, trivial, trivial⟩

theorem a81031 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81031 ⟨trivial, a81030, trivial⟩

theorem a81032 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2025.g81032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81033 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2025.g81033 ⟨a81032, a81031, a81028, trivial, trivial⟩

theorem a81034 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2025.g81034 ⟨trivial, a81033, trivial⟩

theorem a81035 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2025.g81035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81036 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2025.g81036 ⟨a81035, a81034, trivial, trivial, a81024, trivial⟩

theorem a81037 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2025.g81037 ⟨trivial, trivial, trivial, trivial⟩

theorem a81038 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2025.g81038 ⟨a81037, trivial⟩

theorem a81039 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2025.g81039 ⟨a81038, trivial⟩

theorem a81040 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2026.g81040 ⟨trivial, trivial, trivial, trivial⟩

theorem a81041 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2026.g81041 ⟨trivial, trivial, trivial, trivial⟩

theorem a81042 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2026.g81042 ⟨a81041, trivial⟩

theorem a81043 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2026.g81043 ⟨trivial, a81042, a81040, trivial⟩

theorem a81044 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2026.g81044 ⟨a81043, a81039, trivial⟩

theorem a81045 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2026.g81045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81046 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2026.g81046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81047 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2026.g81047 ⟨a81046, trivial, trivial⟩

theorem a81048 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2026.g81048 ⟨trivial, trivial, a81047, trivial⟩

theorem a81049 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2026.g81049 ⟨trivial, trivial, trivial⟩

theorem a81050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81050 ⟨trivial, a81049, trivial⟩

theorem a81051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2026.g81051 ⟨trivial, trivial, trivial, trivial⟩

theorem a81052 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81052 ⟨trivial, a81051, trivial⟩

theorem a81053 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2026.g81053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81054 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2026.g81054 ⟨a81053, a81052, trivial⟩

theorem a81055 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81055 ⟨trivial, a81054, trivial⟩

theorem a81056 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2026.g81056 ⟨trivial, a81055, a81050, trivial⟩

theorem a81057 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2026.g81057 ⟨trivial, trivial, trivial⟩

theorem a81058 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2026.g81058 ⟨trivial, trivial, a81057, trivial⟩

theorem a81059 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2026.g81059 ⟨trivial, trivial, trivial, trivial⟩

theorem a81060 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2026.g81060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81061 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 94 Block2026.g81061 ⟨a81060, trivial, a81059, trivial, trivial, trivial, trivial, a81058, trivial⟩

theorem a81062 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2026.g81062 ⟨a81061, a81056, trivial, trivial⟩

theorem a81063 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81063 ⟨trivial, a81062, trivial⟩

theorem a81064 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2026.g81064 ⟨trivial, trivial, trivial, trivial⟩

theorem a81065 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2026.g81065 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81066 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81066 ⟨trivial, a81065, trivial⟩

theorem a81067 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2026.g81067 ⟨trivial, a81066, trivial, trivial, trivial, trivial, trivial, a81064, trivial⟩

theorem a81068 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2026.g81068 ⟨a81067, a81063, a81048, a81045, trivial, trivial⟩

theorem a81069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2026.g81069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81070 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2026.g81070 ⟨trivial, trivial, a81069, trivial⟩

theorem a81071 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2026.g81071 ⟨trivial, trivial, trivial⟩

theorem a81072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81072 ⟨trivial, a81071, trivial⟩

theorem a81073 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81073 ⟨trivial, a81072, trivial⟩

theorem a81074 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2026.g81074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81075 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2026.g81075 ⟨a81074, a81073, trivial, trivial⟩

theorem a81076 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81076 ⟨trivial, a81075, trivial⟩

theorem a81077 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2026.g81077 ⟨trivial, a81076, trivial, trivial⟩

theorem a81078 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2026.g81078 ⟨trivial, trivial, trivial⟩

theorem a81079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2026.g81079 ⟨trivial, a81078, trivial⟩

theorem a81080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2027.g81080 ⟨trivial, trivial, trivial⟩

theorem a81081 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81081 ⟨trivial, a81080, trivial⟩

theorem a81082 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81082 ⟨trivial, a81081, trivial⟩

theorem a81083 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2027.g81083 ⟨trivial, a81082, a81079, trivial⟩

theorem a81084 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2027.g81084 ⟨trivial, trivial, trivial, trivial⟩

theorem a81085 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2027.g81085 ⟨trivial, trivial, trivial, trivial⟩

theorem a81086 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2027.g81086 ⟨trivial, trivial, a81085, trivial, trivial, trivial, trivial, a81084, trivial⟩

theorem a81087 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2027.g81087 ⟨a81086, a81083, trivial, trivial⟩

theorem a81088 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81088 ⟨trivial, a81087, trivial⟩

theorem a81089 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2027.g81089 ⟨trivial, trivial, trivial⟩

theorem a81090 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2027.g81090 ⟨trivial, a81089, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81091 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2027.g81091 ⟨a81090, a81088, a81077, trivial, trivial, trivial⟩

theorem a81092 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81092 ⟨trivial, a81091, trivial⟩

theorem a81093 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2027.g81093 ⟨trivial, trivial, trivial, trivial⟩

theorem a81094 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81094 ⟨trivial, a81093, trivial⟩

theorem a81095 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2027.g81095 ⟨trivial, a81094, trivial, trivial, trivial, trivial, trivial⟩

theorem a81096 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2027.g81096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81097 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81097 ⟨trivial, a81096, trivial⟩

theorem a81098 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2027.g81098 ⟨trivial, a81097, trivial, trivial, trivial, trivial, trivial⟩

theorem a81099 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81099 ⟨trivial, a81098, trivial⟩

theorem a81100 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2027.g81100 ⟨trivial, a81099, trivial, trivial, trivial, trivial, a81095, trivial⟩

theorem a81101 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2027.g81101 ⟨a81100, a81092, a81070, a81068, trivial⟩

theorem a81102 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2027.g81102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81103 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81103 ⟨trivial, a81102, trivial⟩

theorem a81104 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2027.g81104 ⟨a81103, a81101, trivial⟩

theorem a81105 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2027.g81105 ⟨trivial, trivial, trivial, trivial⟩

theorem a81106 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81106 ⟨trivial, a81105, trivial⟩

theorem a81107 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2027.g81107 ⟨trivial, a81106, trivial, trivial, trivial, trivial⟩

theorem a81108 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2027.g81108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81109 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81109 ⟨trivial, a81108, trivial⟩

theorem a81110 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2027.g81110 ⟨trivial, a81109, trivial, trivial, trivial, a81107, trivial⟩

theorem a81111 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2027.g81111 ⟨trivial, trivial, trivial, trivial⟩

theorem a81112 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2027.g81112 ⟨trivial, a81111, trivial, trivial, trivial⟩

theorem a81113 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81113 ⟨trivial, a81112, trivial⟩

theorem a81114 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2027.g81114 ⟨trivial, a81113, trivial, trivial, trivial, trivial, trivial⟩

theorem a81115 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2027.g81115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81116 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2027.g81116 ⟨trivial, a81115, trivial⟩

theorem a81117 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2027.g81117 ⟨trivial, a81116, trivial, trivial⟩

theorem a81118 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2027.g81118 ⟨trivial, trivial, trivial, trivial⟩

theorem a81119 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2027.g81119 ⟨trivial, a81118, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
