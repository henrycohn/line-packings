module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2376
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2377
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2378
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2379
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0593

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a95040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2376.g95040 ⟨trivial, trivial, trivial, trivial⟩

theorem a95041 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2376.g95041 ⟨trivial, trivial, trivial⟩

theorem a95042 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2376.g95042 ⟨a95041, trivial⟩

theorem a95043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2376.g95043 ⟨trivial, a95042, trivial, trivial, trivial⟩

theorem a95044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2376.g95044 ⟨a95043, trivial, a95040, trivial⟩

theorem a95045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2376.g95045 ⟨a95044, trivial⟩

theorem a95046 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2376.g95046 ⟨trivial, trivial, trivial⟩

theorem a95047 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95047 ⟨trivial, a95046, trivial⟩

theorem a95048 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2376.g95048 ⟨trivial, a95047, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95049 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2376.g95049 ⟨a95048, trivial, trivial⟩

theorem a95050 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95050 ⟨trivial, a95049, trivial⟩

theorem a95051 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2376.g95051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95052 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2376.g95052 ⟨a95051, a95050, trivial, trivial, trivial⟩

theorem a95053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2376.g95053 ⟨a95052, a95045, trivial⟩

theorem a95054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2376.g95054 ⟨trivial, trivial, trivial⟩

theorem a95055 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2376.g95055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2376.g95056 ⟨a95055, trivial, trivial⟩

theorem a95057 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95057 ⟨trivial, a95056, trivial⟩

theorem a95058 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2376.g95058 ⟨trivial, a95057, trivial, trivial⟩

theorem a95059 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95059 ⟨trivial, a95058, trivial⟩

theorem a95060 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2376.g95060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95061 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2376.g95061 ⟨a95060, a95059, trivial, trivial, a95054, trivial⟩

theorem a95062 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2376.g95062 ⟨a95061, a95053, trivial⟩

theorem a95063 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2376.g95063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95064 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2376.g95064 ⟨a95063, trivial, trivial⟩

theorem a95065 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95065 ⟨trivial, a95064, trivial⟩

theorem a95066 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95066 ⟨trivial, a95065, trivial⟩

theorem a95067 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2376.g95067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2376.g95068 ⟨a95067, a95066, trivial, trivial, trivial⟩

theorem a95069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2376.g95069 ⟨a95068, trivial, trivial⟩

theorem a95070 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2376.g95070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2376.g95071 ⟨a95070, trivial, trivial⟩

theorem a95072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2376.g95072 ⟨trivial, trivial, trivial⟩

theorem a95073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95073 ⟨trivial, a95072, trivial⟩

theorem a95074 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2376.g95074 ⟨trivial, a95073, trivial, trivial⟩

theorem a95075 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95075 ⟨trivial, a95074, trivial⟩

theorem a95076 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95076 ⟨trivial, a95075, trivial⟩

theorem a95077 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2376.g95077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95078 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2376.g95078 ⟨a95077, trivial, trivial⟩

theorem a95079 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2376.g95079 ⟨trivial, a95078, trivial⟩

theorem a95080 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2377.g95080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2377.g95081 ⟨a95080, a95079, a95076, trivial, trivial, a95071, trivial⟩

theorem a95082 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2377.g95082 ⟨a95081, a95069, trivial⟩

theorem a95083 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2377.g95083 ⟨trivial, trivial, trivial, trivial⟩

theorem a95084 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2377.g95084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95085 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2377.g95085 ⟨a95084, trivial, trivial, trivial, a95083, trivial⟩

theorem a95086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2377.g95086 ⟨a95085, a95082, trivial⟩

theorem a95087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95087 ⟨trivial, a95086, trivial⟩

theorem a95088 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2377.g95088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95089 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2377.g95089 ⟨a95088, trivial, trivial⟩

theorem a95090 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2377.g95090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95091 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2377.g95091 ⟨a95090, a95089, trivial⟩

theorem a95092 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2377.g95092 ⟨trivial, trivial, trivial⟩

theorem a95093 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2377.g95093 ⟨trivial, a95092, a95091, trivial⟩

theorem a95094 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2377.g95094 ⟨trivial, trivial, trivial, trivial⟩

theorem a95095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2377.g95095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2377.g95096 ⟨a95095, trivial, trivial⟩

theorem a95097 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2377.g95097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95098 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2377.g95098 ⟨a95097, trivial, trivial⟩

theorem a95099 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95099 ⟨trivial, a95098, trivial⟩

theorem a95100 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2377.g95100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95101 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2377.g95101 ⟨a95100, a95099, a95096, trivial⟩

theorem a95102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2377.g95102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2377.g95103 ⟨a95102, trivial, trivial⟩

theorem a95104 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95104 ⟨trivial, a95103, trivial⟩

theorem a95105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2377.g95105 ⟨trivial, a95104, trivial, trivial⟩

theorem a95106 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95106 ⟨trivial, a95105, trivial⟩

theorem a95107 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2377.g95107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95108 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2377.g95108 ⟨a95107, a95106, a95101, trivial⟩

theorem a95109 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95109 ⟨trivial, a95108, trivial⟩

theorem a95110 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2377.g95110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95111 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95111 ⟨trivial, a95110, trivial⟩

theorem a95112 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2377.g95112 ⟨trivial, a95111, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95113 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2377.g95113 ⟨a95112, a95109, a95094, trivial, trivial, a95093, trivial⟩

theorem a95114 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2377.g95114 ⟨a95113, a95087, a95062, trivial⟩

theorem a95115 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2377.g95115 ⟨a95114, trivial⟩

theorem a95116 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2377.g95116 ⟨trivial, trivial, trivial⟩

theorem a95117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2377.g95117 ⟨trivial, trivial, trivial⟩

theorem a95118 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2377.g95118 ⟨trivial, a95117, trivial⟩

theorem a95119 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2377.g95119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95120 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2378.g95120 ⟨a95119, a95118, a95116, trivial⟩

theorem a95121 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2378.g95121 ⟨a95120, trivial⟩

theorem a95122 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2378.g95122 ⟨a95121, a95115, a95039, trivial⟩

theorem a95123 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2378.g95123 ⟨a95122, a94942, trivial⟩

theorem a95124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2378.g95124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95125 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95125 ⟨trivial, a95124, trivial⟩

theorem a95126 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2378.g95126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95127 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2378.g95127 ⟨a95126, a95125, trivial, trivial, trivial⟩

theorem a95128 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2378.g95128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2378.g95129 ⟨a95128, a95127, trivial⟩

theorem a95130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2378.g95130 ⟨a95129, trivial⟩

theorem a95131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2378.g95131 ⟨a95130, trivial, trivial⟩

theorem a95132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2378.g95132 ⟨trivial, trivial, trivial, trivial⟩

theorem a95133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95133 ⟨trivial, a95132, trivial⟩

theorem a95134 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2378.g95134 ⟨a95133, trivial⟩

theorem a95135 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2378.g95135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95136 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2378.g95136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95135, trivial⟩

theorem a95137 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2378.g95137 ⟨a95136, trivial, trivial, trivial, trivial⟩

theorem a95138 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95138 ⟨trivial, a95137, trivial⟩

theorem a95139 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2378.g95139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95140 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2378.g95140 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95141 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95141 ⟨trivial, a95140, trivial⟩

theorem a95142 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2378.g95142 ⟨trivial, a95141, trivial, trivial, trivial, trivial, a95139, trivial⟩

theorem a95143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2378.g95143 ⟨a95142, a95138, trivial, trivial⟩

theorem a95144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2378.g95144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2378.g95145 ⟨trivial, trivial, trivial, trivial, a95144, trivial⟩

theorem a95146 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2378.g95146 ⟨a95145, a95143, trivial⟩

theorem a95147 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2378.g95147 ⟨a95146, trivial⟩

theorem a95148 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2378.g95148 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95149 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2378.g95149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95150 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95150 ⟨trivial, a95149, trivial⟩

theorem a95151 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95151 ⟨trivial, a95150, trivial⟩

theorem a95152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2378.g95152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95153 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2378.g95153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95152, trivial⟩

theorem a95154 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2378.g95154 ⟨trivial, trivial, trivial, trivial, a95153, trivial⟩

theorem a95155 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2378.g95155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95156 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2378.g95156 ⟨trivial, a95155, trivial⟩

theorem a95157 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2378.g95157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95158 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2378.g95158 ⟨a95157, a95156, trivial, trivial, trivial, trivial, trivial, a95154, trivial⟩

theorem a95159 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2378.g95159 ⟨a95158, a95151, trivial, a95148, trivial, trivial⟩

theorem a95160 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95160 ⟨trivial, a95159, trivial⟩

theorem a95161 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2379.g95161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95162 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2379.g95162 ⟨a95161, trivial, trivial, trivial, trivial, trivial⟩

theorem a95163 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2379.g95163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95164 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95164 ⟨trivial, a95163, trivial⟩

theorem a95165 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2379.g95165 ⟨trivial, a95164, trivial, trivial, trivial, trivial, trivial⟩

theorem a95166 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95166 ⟨trivial, a95165, trivial⟩

theorem a95167 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2379.g95167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95168 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2379.g95168 ⟨a95167, a95166, trivial, trivial, trivial, trivial, trivial, a95162, trivial⟩

theorem a95169 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2379.g95169 ⟨a95168, a95160, trivial, trivial, trivial⟩

theorem a95170 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2379.g95170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95171 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95171 ⟨trivial, a95170, trivial⟩

theorem a95172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2379.g95172 ⟨trivial, a95171, trivial, trivial, trivial, trivial⟩

theorem a95173 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2379.g95173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95174 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95174 ⟨trivial, a95173, trivial⟩

theorem a95175 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2379.g95175 ⟨trivial, a95174, trivial, trivial, trivial, trivial⟩

theorem a95176 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95176 ⟨trivial, a95175, trivial⟩

theorem a95177 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2379.g95177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95178 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2379.g95178 ⟨a95177, a95176, trivial, trivial, trivial, a95172, trivial⟩

theorem a95179 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2379.g95179 ⟨a95178, a95169, trivial⟩

theorem a95180 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2379.g95180 ⟨a95179, trivial⟩

theorem a95181 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2379.g95181 ⟨trivial, trivial, trivial⟩

theorem a95182 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2379.g95182 ⟨trivial, a95181, trivial, trivial, trivial, trivial⟩

theorem a95183 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95183 ⟨trivial, a95182, trivial⟩

theorem a95184 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2379.g95184 ⟨trivial, a95183, trivial, trivial, trivial⟩

theorem a95185 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95185 ⟨trivial, a95184, trivial⟩

theorem a95186 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2379.g95186 ⟨a95185, trivial⟩

theorem a95187 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2379.g95187 ⟨a95186, a95180, a95147, a95134, trivial⟩

theorem a95188 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2379.g95188 ⟨a95187, a95131, trivial⟩

theorem a95189 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2379.g95189 ⟨a95188, trivial⟩

theorem a95190 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2379.g95190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95191 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2379.g95191 ⟨a95190, trivial, trivial, trivial⟩

theorem a95192 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2379.g95192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2379.g95193 ⟨a95192, trivial, a95191, trivial⟩

theorem a95194 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2379.g95194 ⟨trivial, trivial, trivial, trivial⟩

theorem a95195 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2379.g95195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95194, trivial⟩

theorem a95196 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2379.g95196 ⟨a95195, trivial, trivial, trivial, trivial⟩

theorem a95197 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2379.g95197 ⟨trivial, a95196, trivial⟩

theorem a95198 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2379.g95198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95199 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2379.g95199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
