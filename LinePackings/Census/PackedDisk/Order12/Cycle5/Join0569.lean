module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2276
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2277
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2278
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2279
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0549
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0550
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0561
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0563
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0564
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0567
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0568

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a91040 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91040 ⟨trivial, a91039, trivial⟩

theorem a91041 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2276.g91041 ⟨trivial, trivial, trivial, trivial⟩

theorem a91042 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2276.g91042 ⟨trivial, trivial, trivial, trivial⟩

theorem a91043 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91043 ⟨trivial, a91042, trivial⟩

theorem a91044 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2276.g91044 ⟨trivial, a91043, trivial, trivial⟩

theorem a91045 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2276.g91045 ⟨trivial, trivial, trivial, trivial⟩

theorem a91046 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91046 ⟨trivial, a91045, trivial⟩

theorem a91047 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2276.g91047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91048 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2276.g91048 ⟨a91047, a91046, a91044, trivial, trivial, trivial, trivial, a91041, trivial⟩

theorem a91049 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2276.g91049 ⟨a91048, a91040, a91028, a91016, trivial⟩

theorem a91050 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2276.g91050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91051 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91051 ⟨trivial, a91050, trivial⟩

theorem a91052 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2276.g91052 ⟨a91051, a91049, trivial⟩

theorem a91053 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2276.g91053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91054 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2276.g91054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91055 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2276.g91055 ⟨trivial, trivial, trivial⟩

theorem a91056 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91056 ⟨trivial, a91055, trivial⟩

theorem a91057 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91057 ⟨trivial, a91056, trivial⟩

theorem a91058 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91058 ⟨trivial, a91057, trivial⟩

theorem a91059 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 17 Block2276.g91059 ⟨trivial, a91058, a91054, a91053, trivial, trivial⟩

theorem a91060 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2276.g91060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91061 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2276.g91061 ⟨trivial, trivial, a91060, trivial⟩

theorem a91062 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2276.g91062 ⟨trivial, trivial, trivial⟩

theorem a91063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91063 ⟨trivial, a91062, trivial⟩

theorem a91064 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91064 ⟨trivial, a91063, trivial⟩

theorem a91065 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2276.g91065 ⟨trivial, a91064, trivial, trivial⟩

theorem a91066 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2276.g91066 ⟨trivial, trivial, trivial, trivial⟩

theorem a91067 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91067 ⟨trivial, a91066, trivial⟩

theorem a91068 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2276.g91068 ⟨trivial, a91067, trivial, trivial, a91065, trivial⟩

theorem a91069 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91069 ⟨trivial, a91068, trivial⟩

theorem a91070 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2276.g91070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91071 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 62 Block2276.g91071 ⟨a91070, a91069, a91061, trivial, trivial, trivial, trivial, trivial, a91059, trivial⟩

theorem a91072 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2276.g91072 ⟨a91071, a91052, a91011, a91008, a91007, a91006, trivial⟩

theorem a91073 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2276.g91073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91074 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2276.g91074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91075 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91075 ⟨trivial, a91074, trivial⟩

theorem a91076 : GoodAt (mkPar 12 5) tab12 [0, 1, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2276.g91076 ⟨trivial, a91075, trivial, trivial, trivial, a91073, trivial⟩

theorem a91077 : GoodAt (mkPar 12 5) tab12 [1, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2276.g91077 ⟨trivial, a91076, trivial⟩

theorem a91078 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2276.g91078 ⟨a91077, a91072, trivial⟩

theorem a91079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2276.g91079 ⟨trivial, trivial, trivial, trivial⟩

theorem a91080 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91080 ⟨trivial, a91079, trivial⟩

theorem a91081 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91081 ⟨trivial, a91080, trivial⟩

theorem a91082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91082 ⟨trivial, a91081, trivial⟩

theorem a91083 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91083 ⟨trivial, a91082, trivial⟩

theorem a91084 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2277.g91084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91085 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2277.g91085 ⟨a91084, a91083, trivial, trivial, trivial⟩

theorem a91086 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2277.g91086 ⟨trivial, trivial, trivial, trivial⟩

theorem a91087 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2277.g91087 ⟨trivial, trivial, trivial⟩

theorem a91088 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91088 ⟨trivial, a91087, trivial⟩

theorem a91089 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2277.g91089 ⟨trivial, a91088, a91086, trivial, trivial⟩

theorem a91090 : GoodAt (mkPar 12 5) tab12 [5, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91090 ⟨trivial, a91089, trivial⟩

theorem a91091 : GoodAt (mkPar 12 5) tab12 [6, 0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2277.g91091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91092 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2277.g91092 ⟨a91091, a91090, trivial, trivial, trivial, trivial, a91085, trivial⟩

theorem a91093 : GoodAt (mkPar 12 5) tab12 [0, 4, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2277.g91093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91094 : GoodAt (mkPar 12 5) tab12 [4, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2277.g91094 ⟨trivial, trivial, trivial, a91093, trivial⟩

theorem a91095 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2277.g91095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91096 : GoodAt (mkPar 12 5) tab12 [1, 7, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2277.g91096 ⟨trivial, trivial, a91095, trivial⟩

theorem a91097 : GoodAt (mkPar 12 5) tab12 [7, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2277.g91097 ⟨trivial, trivial, a91096, trivial, trivial⟩

theorem a91098 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2277.g91098 ⟨trivial, trivial, trivial, trivial⟩

theorem a91099 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91099 ⟨trivial, a91098, trivial⟩

theorem a91100 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2277.g91100 ⟨trivial, a91099, trivial, trivial, trivial, trivial⟩

theorem a91101 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2277.g91101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91102 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91102 ⟨trivial, a91101, trivial⟩

theorem a91103 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2277.g91103 ⟨trivial, a91102, trivial, trivial, trivial, a91100, trivial⟩

theorem a91104 : GoodAt (mkPar 12 5) tab12 [8, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2277.g91104 ⟨trivial, trivial, a91103, trivial⟩

theorem a91105 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2277.g91105 ⟨trivial, trivial, trivial, trivial⟩

theorem a91106 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2277.g91106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91107 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91107 ⟨trivial, a91106, trivial⟩

theorem a91108 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91108 ⟨trivial, a91107, trivial⟩

theorem a91109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2277.g91109 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91110 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91110 ⟨trivial, a91109, trivial⟩

theorem a91111 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91111 ⟨trivial, a91110, trivial⟩

theorem a91112 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91112 ⟨trivial, a91111, trivial⟩

theorem a91113 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2277.g91113 ⟨trivial, a91112, trivial, trivial⟩

theorem a91114 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2277.g91114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91115 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2277.g91115 ⟨a91114, a91113, a91108, trivial⟩

theorem a91116 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2277.g91116 ⟨trivial, a91115, trivial⟩

theorem a91117 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2277.g91117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91118 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2277.g91118 ⟨a91117, a91116, a91105, trivial, trivial, trivial⟩

theorem a91119 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2277.g91119 ⟨trivial, trivial, trivial, trivial⟩

theorem a91120 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2278.g91120 ⟨trivial, trivial, trivial, trivial⟩

theorem a91121 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2278.g91121 ⟨trivial, trivial, trivial, trivial⟩

theorem a91122 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2278.g91122 ⟨trivial, a91121, trivial⟩

theorem a91123 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2278.g91123 ⟨trivial, a91122, trivial, trivial⟩

theorem a91124 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2278.g91124 ⟨trivial, trivial, trivial⟩

theorem a91125 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2278.g91125 ⟨trivial, trivial, trivial, trivial⟩

theorem a91126 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2278.g91126 ⟨trivial, a91125, a91124, trivial⟩

theorem a91127 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2278.g91127 ⟨trivial, a91126, trivial⟩

theorem a91128 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block2278.g91128 ⟨trivial, a91127, a91123, trivial, a91120, trivial⟩

theorem a91129 : GoodAt (mkPar 12 5) tab12 [5, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2278.g91129 ⟨trivial, a91128, trivial⟩

theorem a91130 : GoodAt (mkPar 12 5) tab12 [6, 0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2278.g91130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91131 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2278.g91131 ⟨a91130, a91129, a91119, trivial, trivial, trivial, a91118, trivial⟩

theorem a91132 : GoodAt (mkPar 12 5) tab12 [9, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2278.g91132 ⟨trivial, a91131, trivial⟩

theorem a91133 : GoodAt (mkPar 12 5) tab12 [0, 10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2278.g91133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91134 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2278.g91134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91135 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 9, 10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2278.g91135 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91136 : GoodAt (mkPar 12 5) tab12 [6, 0, 9, 10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2278.g91136 ⟨a91135, trivial⟩

theorem a91137 : GoodAt (mkPar 12 5) tab12 [0, 9, 10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2278.g91137 ⟨a91136, trivial, trivial, trivial, trivial, trivial, a91134, trivial⟩

theorem a91138 : GoodAt (mkPar 12 5) tab12 [9, 10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2278.g91138 ⟨a91137, trivial⟩

theorem a91139 : GoodAt (mkPar 12 5) tab12 [10, 9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 510 Block2278.g91139 ⟨a91138, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a91133, trivial⟩

theorem a91140 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 11 110 Block2278.g91140 ⟨a91139, a91132, a91104, a91097, trivial, trivial, a91094, trivial, trivial, trivial, a91092, trivial⟩

theorem a91141 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 14 Block2278.g91141 ⟨a91140, a91078, a90954, a90927, a90914, a90913, trivial, trivial, trivial, a90912, trivial⟩

theorem a91142 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2278.g91142 ⟨a91141, a90831, a90257, a90161, a90136, trivial, trivial, a90133, trivial⟩

theorem a91143 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2278.g91143 ⟨a91142, a89780, a88156, a88025, a87956, trivial⟩

theorem a91144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2278.g91144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91145 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2278.g91145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91146 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2278.g91146 ⟨a91145, trivial, trivial, a91144, trivial⟩

theorem a91147 : GoodAt (mkPar 12 5) tab12 [1, 1, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2278.g91147 ⟨trivial, trivial, trivial, a91146, trivial⟩

theorem a91148 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2278.g91148 ⟨a91147, trivial, trivial⟩

theorem a91149 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2278.g91149 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91150 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2278.g91150 ⟨a91149, trivial⟩

theorem a91151 : GoodAt (mkPar 12 5) tab12 [1, 2, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2278.g91151 ⟨a91150, trivial, trivial⟩

theorem a91152 : GoodAt (mkPar 12 5) tab12 [2, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2278.g91152 ⟨a91151, trivial, trivial⟩

theorem a91153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2278.g91153 ⟨trivial, trivial, trivial, trivial⟩

theorem a91154 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2278.g91154 ⟨a91153, trivial, trivial⟩

theorem a91155 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2278.g91155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2278.g91156 ⟨a91155, trivial, trivial, trivial⟩

theorem a91157 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2278.g91157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91158 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2278.g91158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91159 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2278.g91159 ⟨a91158, trivial, trivial, a91157, trivial⟩

theorem a91160 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2279.g91160 ⟨a91159, trivial, trivial, a91156, trivial⟩

theorem a91161 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2279.g91161 ⟨a91160, a91154, trivial⟩

theorem a91162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2279.g91162 ⟨trivial, trivial, trivial⟩

theorem a91163 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91163 ⟨trivial, a91162, trivial⟩

theorem a91164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2279.g91164 ⟨a91163, a91161, trivial⟩

theorem a91165 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2279.g91165 ⟨trivial, trivial, trivial⟩

theorem a91166 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2279.g91166 ⟨trivial, trivial, trivial⟩

theorem a91167 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2279.g91167 ⟨trivial, trivial, trivial, trivial⟩

theorem a91168 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2279.g91168 ⟨a91167, a91166, a91165, trivial⟩

theorem a91169 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2279.g91169 ⟨a91168, a91164, trivial⟩

theorem a91170 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2279.g91170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2279.g91171 ⟨a91170, trivial, trivial, trivial⟩

theorem a91172 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2279.g91172 ⟨trivial, trivial, trivial⟩

theorem a91173 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2279.g91173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91174 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2279.g91174 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91175 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2279.g91175 ⟨a91174, trivial, trivial, trivial, a91173, trivial⟩

theorem a91176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2279.g91176 ⟨a91175, a91172, trivial, a91171, trivial⟩

theorem a91177 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2279.g91177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91178 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91178 ⟨trivial, a91177, trivial⟩

theorem a91179 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2279.g91179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2279.g91180 ⟨a91179, a91178, trivial, trivial, trivial, trivial⟩

theorem a91181 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2279.g91181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91182 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91182 ⟨trivial, a91181, trivial⟩

theorem a91183 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2279.g91183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91184 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2279.g91184 ⟨trivial, trivial, trivial, trivial, trivial, a91183, trivial⟩

theorem a91185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2279.g91185 ⟨a91184, a91182, trivial, trivial, a91180, trivial⟩

theorem a91186 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2279.g91186 ⟨a91185, a91176, trivial⟩

theorem a91187 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2279.g91187 ⟨trivial, trivial, trivial, trivial⟩

theorem a91188 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91188 ⟨trivial, a91187, trivial⟩

theorem a91189 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2279.g91189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91190 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2279.g91190 ⟨a91189, a91188, trivial, trivial, trivial, trivial⟩

theorem a91191 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2279.g91191 ⟨trivial, trivial, trivial, trivial⟩

theorem a91192 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91192 ⟨trivial, a91191, trivial⟩

theorem a91193 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2279.g91193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2279.g91194 ⟨a91193, a91192, trivial, trivial, trivial, trivial⟩

theorem a91195 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91195 ⟨trivial, a91194, trivial⟩

theorem a91196 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2279.g91196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91197 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2279.g91197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91198 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2279.g91198 ⟨trivial, a91197, trivial⟩

theorem a91199 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2279.g91199 ⟨trivial, a91198, trivial, trivial, trivial, trivial, a91196, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
