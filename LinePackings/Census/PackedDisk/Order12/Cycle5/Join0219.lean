module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0876
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0877
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0878
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0879
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0208
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0210
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0213
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0214
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0218

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a35040 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35040 ⟨trivial, a35039, trivial⟩

theorem a35041 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block0876.g35041 ⟨trivial, a35040, a35038, a35037, trivial⟩

theorem a35042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0876.g35042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35043 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0876.g35043 ⟨trivial, trivial, trivial, trivial⟩

theorem a35044 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0876.g35044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0876.g35045 ⟨a35044, a35043, trivial, trivial⟩

theorem a35046 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35046 ⟨trivial, a35045, trivial⟩

theorem a35047 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0876.g35047 ⟨trivial, a35046, a35042, trivial, trivial⟩

theorem a35048 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0876.g35048 ⟨trivial, trivial, trivial, trivial⟩

theorem a35049 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35049 ⟨trivial, a35048, trivial⟩

theorem a35050 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0876.g35050 ⟨trivial, a35049, trivial, trivial, trivial⟩

theorem a35051 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35051 ⟨trivial, a35050, trivial⟩

theorem a35052 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0876.g35052 ⟨trivial, a35051, trivial, a35047, trivial⟩

theorem a35053 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35053 ⟨trivial, a35052, trivial⟩

theorem a35054 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0876.g35054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35055 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0876.g35055 ⟨a35054, a35053, trivial, trivial, trivial, trivial, a35041, trivial⟩

theorem a35056 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0876.g35056 ⟨a35055, a35035, a34968, a34966, trivial⟩

theorem a35057 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0876.g35057 ⟨a35056, trivial⟩

theorem a35058 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0876.g35058 ⟨a35057, a34935, trivial, trivial, a34255, trivial⟩

theorem a35059 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0876.g35059 ⟨a35058, a34125, trivial, a33670, trivial⟩

theorem a35060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0876.g35060 ⟨a35059, trivial, trivial⟩

theorem a35061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0876.g35061 ⟨a35060, a33407, trivial⟩

theorem a35062 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0876.g35062 ⟨trivial, trivial, trivial⟩

theorem a35063 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35063 ⟨trivial, a35062, trivial⟩

theorem a35064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0876.g35064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0876.g35065 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35066 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0876.g35066 ⟨trivial, a35065, a35064, trivial⟩

theorem a35067 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0876.g35067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35068 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0876.g35068 ⟨a35067, trivial, a35066, trivial⟩

theorem a35069 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0876.g35069 ⟨trivial, trivial, trivial⟩

theorem a35070 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35070 ⟨trivial, a35069, trivial⟩

theorem a35071 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0876.g35071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35072 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0876.g35072 ⟨trivial, trivial, trivial, a35071, trivial⟩

theorem a35073 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0876.g35073 ⟨trivial, trivial, trivial, trivial, trivial, a35072, trivial⟩

theorem a35074 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0876.g35074 ⟨a35073, a35070, trivial, trivial, trivial, a35068, trivial⟩

theorem a35075 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0876.g35075 ⟨a35074, a35063, trivial, trivial, trivial⟩

theorem a35076 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0876.g35076 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35077 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0876.g35077 ⟨a35076, trivial, trivial, trivial, trivial⟩

theorem a35078 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35078 ⟨trivial, a35077, trivial⟩

theorem a35079 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0876.g35079 ⟨trivial, a35078, trivial⟩

theorem a35080 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0877.g35080 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35081 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0877.g35081 ⟨trivial, trivial, trivial, trivial⟩

theorem a35082 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0877.g35082 ⟨trivial, trivial, a35081, trivial⟩

theorem a35083 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35083 ⟨trivial, a35082, trivial⟩

theorem a35084 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0877.g35084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35085 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0877.g35085 ⟨trivial, trivial, trivial, a35084, trivial⟩

theorem a35086 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0877.g35086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35087 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0877.g35087 ⟨trivial, trivial, trivial, a35086, trivial⟩

theorem a35088 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35088 ⟨trivial, a35087, trivial⟩

theorem a35089 : GoodAt (mkPar 12 5) tab12 [5, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0877.g35089 ⟨trivial, a35088, trivial, trivial, trivial, trivial, trivial, a35085, trivial⟩

theorem a35090 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 11 Block0877.g35090 ⟨a35089, a35083, trivial, a35080, trivial, trivial, trivial⟩

theorem a35091 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0877.g35091 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35092 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35092 ⟨trivial, a35091, trivial⟩

theorem a35093 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35093 ⟨trivial, a35092, trivial⟩

theorem a35094 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0877.g35094 ⟨trivial, trivial, trivial⟩

theorem a35095 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0877.g35095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35096 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0877.g35096 ⟨a35095, a35094, trivial, trivial, trivial, trivial⟩

theorem a35097 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35097 ⟨trivial, a35096, trivial⟩

theorem a35098 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0877.g35098 ⟨trivial, trivial, trivial⟩

theorem a35099 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0877.g35099 ⟨trivial, a35098, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35100 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0877.g35100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35101 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35101 ⟨trivial, a35100, trivial⟩

theorem a35102 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0877.g35102 ⟨trivial, a35101, trivial, trivial, trivial, trivial, a35099, trivial⟩

theorem a35103 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0877.g35103 ⟨a35102, a35097, a35093, trivial, trivial, trivial, a35090, trivial⟩

theorem a35104 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0877.g35104 ⟨a35103, a35079, a35075, trivial⟩

theorem a35105 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0877.g35105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35106 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0877.g35106 ⟨a35105, trivial, trivial, trivial⟩

theorem a35107 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35107 ⟨trivial, a35106, trivial⟩

theorem a35108 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0877.g35108 ⟨a35107, a35104, trivial⟩

theorem a35109 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0877.g35109 ⟨trivial, trivial, trivial, trivial⟩

theorem a35110 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0877.g35110 ⟨trivial, trivial, trivial, trivial⟩

theorem a35111 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0877.g35111 ⟨trivial, trivial, a35110, trivial⟩

theorem a35112 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0877.g35112 ⟨trivial, trivial, trivial⟩

theorem a35113 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0877.g35113 ⟨trivial, a35112, trivial, trivial, trivial, trivial, a35111, trivial⟩

theorem a35114 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0877.g35114 ⟨a35113, a35109, trivial, trivial, trivial⟩

theorem a35115 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0877.g35115 ⟨trivial, trivial, trivial, trivial⟩

theorem a35116 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0877.g35116 ⟨trivial, trivial, trivial, trivial⟩

theorem a35117 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0877.g35117 ⟨trivial, a35116, trivial⟩

theorem a35118 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0877.g35118 ⟨trivial, a35117, trivial, trivial, trivial, trivial, trivial⟩

theorem a35119 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0877.g35119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35120 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35120 ⟨trivial, a35119, trivial⟩

theorem a35121 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0878.g35121 ⟨trivial, a35120, trivial, trivial, trivial, trivial, trivial, a35118, trivial⟩

theorem a35122 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0878.g35122 ⟨a35121, a35115, a35114, trivial⟩

theorem a35123 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0878.g35123 ⟨trivial, trivial, trivial⟩

theorem a35124 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0878.g35124 ⟨trivial, trivial, trivial, trivial⟩

theorem a35125 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35125 ⟨trivial, a35124, trivial⟩

theorem a35126 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35126 ⟨trivial, a35125, trivial⟩

theorem a35127 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0878.g35127 ⟨trivial, trivial, trivial, trivial⟩

theorem a35128 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0878.g35128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35127, trivial⟩

theorem a35129 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0878.g35129 ⟨a35128, a35126, trivial, trivial, trivial, trivial⟩

theorem a35130 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0878.g35130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35131 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0878.g35131 ⟨a35130, trivial, trivial, trivial, trivial, trivial⟩

theorem a35132 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35132 ⟨trivial, a35131, trivial⟩

theorem a35133 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0878.g35133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35134 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0878.g35134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35135 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35135 ⟨trivial, a35134, trivial⟩

theorem a35136 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0878.g35136 ⟨trivial, a35135, trivial, trivial, trivial, trivial, trivial, a35133, trivial⟩

theorem a35137 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0878.g35137 ⟨a35136, a35132, trivial, a35129, trivial⟩

theorem a35138 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0878.g35138 ⟨trivial, trivial, trivial⟩

theorem a35139 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0878.g35139 ⟨a35138, a35137, trivial⟩

theorem a35140 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0878.g35140 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35141 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0878.g35141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35142 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35142 ⟨trivial, a35141, trivial⟩

theorem a35143 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0878.g35143 ⟨trivial, a35142, trivial, a35140, trivial⟩

theorem a35144 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0878.g35144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35145 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0878.g35145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35146 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35146 ⟨trivial, a35145, trivial⟩

theorem a35147 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0878.g35147 ⟨trivial, a35146, trivial, trivial, a35144, trivial⟩

theorem a35148 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35148 ⟨trivial, a35147, trivial⟩

theorem a35149 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0878.g35149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35150 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0878.g35150 ⟨a35149, a35148, trivial, trivial, trivial, trivial, trivial, a35143, trivial⟩

theorem a35151 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0878.g35151 ⟨a35150, a35139, a35123, trivial, trivial, trivial, a35122, trivial⟩

theorem a35152 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0878.g35152 ⟨a35151, a35108, trivial, trivial, trivial⟩

theorem a35153 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0878.g35153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35154 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0878.g35154 ⟨a35153, trivial, trivial, trivial⟩

theorem a35155 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0878.g35155 ⟨trivial, a35154, trivial⟩

theorem a35156 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0878.g35156 ⟨trivial, a35155, trivial, trivial⟩

theorem a35157 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0878.g35157 ⟨trivial, trivial, trivial⟩

theorem a35158 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0878.g35158 ⟨trivial, trivial, trivial, trivial⟩

theorem a35159 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0878.g35159 ⟨trivial, trivial, a35158, trivial⟩

theorem a35160 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0879.g35160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a35159, trivial⟩

theorem a35161 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0879.g35161 ⟨a35160, a35157, trivial, trivial, trivial⟩

theorem a35162 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0879.g35162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35163 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0879.g35163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35164 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35164 ⟨trivial, a35163, trivial⟩

theorem a35165 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0879.g35165 ⟨trivial, a35164, trivial, trivial, trivial, trivial, trivial, a35162, trivial⟩

theorem a35166 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0879.g35166 ⟨a35165, trivial, a35161, trivial⟩

theorem a35167 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35167 ⟨trivial, a35166, trivial⟩

theorem a35168 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0879.g35168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35169 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0879.g35169 ⟨trivial, trivial, trivial, a35168, trivial⟩

theorem a35170 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0879.g35170 ⟨trivial, trivial, trivial⟩

theorem a35171 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0879.g35171 ⟨trivial, a35170, trivial, trivial⟩

theorem a35172 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0879.g35172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35173 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0879.g35173 ⟨trivial, trivial, trivial⟩

theorem a35174 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0879.g35174 ⟨trivial, a35173, trivial, a35172, trivial⟩

theorem a35175 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35175 ⟨trivial, a35174, trivial⟩

theorem a35176 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0879.g35176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35177 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0879.g35177 ⟨a35176, a35175, trivial, a35171, trivial, trivial, trivial, trivial, a35169, trivial⟩

theorem a35178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0879.g35178 ⟨a35177, a35167, a35156, trivial, trivial, trivial⟩

theorem a35179 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0879.g35179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35180 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0879.g35180 ⟨a35179, trivial, trivial, trivial, trivial, trivial⟩

theorem a35181 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0879.g35181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35182 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0879.g35182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a35181, trivial⟩

theorem a35183 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0879.g35183 ⟨a35182, trivial, trivial, a35180, trivial⟩

theorem a35184 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35184 ⟨trivial, a35183, trivial⟩

theorem a35185 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0879.g35185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35186 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0879.g35186 ⟨trivial, trivial, trivial, trivial, a35185, trivial⟩

theorem a35187 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0879.g35187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35188 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35188 ⟨trivial, a35187, trivial⟩

theorem a35189 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0879.g35189 ⟨trivial, a35188, trivial, trivial, trivial, trivial, trivial, a35186, trivial⟩

theorem a35190 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0879.g35190 ⟨a35189, a35184, trivial, trivial, trivial, trivial⟩

theorem a35191 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35191 ⟨trivial, a35190, trivial⟩

theorem a35192 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0879.g35192 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35193 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0879.g35193 ⟨trivial, trivial, trivial, a35192, trivial⟩

theorem a35194 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35194 ⟨trivial, a35193, trivial⟩

theorem a35195 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0879.g35195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35196 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0879.g35196 ⟨a35195, a35194, trivial, trivial, trivial, trivial, trivial⟩

theorem a35197 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0879.g35197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35198 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0879.g35198 ⟨trivial, trivial, trivial, trivial, a35197, trivial⟩

theorem a35199 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0879.g35199 ⟨trivial, a35198, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
