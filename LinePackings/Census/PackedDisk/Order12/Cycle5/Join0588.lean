module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2352
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2353
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2354
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2355
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0586
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0587

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a94080 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2352.g94080 ⟨a94079, a94078, trivial⟩

theorem a94081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2352.g94081 ⟨trivial, trivial, trivial⟩

theorem a94082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2352.g94082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94083 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2352.g94083 ⟨a94082, a94081, trivial⟩

theorem a94084 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2352.g94084 ⟨trivial, trivial, trivial, trivial⟩

theorem a94085 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2352.g94085 ⟨trivial, trivial, trivial, trivial, trivial, a94084, trivial⟩

theorem a94086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2352.g94086 ⟨a94085, a94083, trivial⟩

theorem a94087 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94087 ⟨trivial, a94086, trivial⟩

theorem a94088 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2352.g94088 ⟨trivial, trivial, trivial, trivial⟩

theorem a94089 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94089 ⟨trivial, a94088, trivial⟩

theorem a94090 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2352.g94090 ⟨trivial, a94089, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94091 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2352.g94091 ⟨a94090, a94087, trivial, trivial⟩

theorem a94092 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94092 ⟨trivial, a94091, trivial⟩

theorem a94093 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2352.g94093 ⟨trivial, trivial, trivial, trivial⟩

theorem a94094 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94094 ⟨trivial, a94093, trivial⟩

theorem a94095 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2352.g94095 ⟨trivial, a94094, trivial, trivial, trivial⟩

theorem a94096 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2352.g94096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94097 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94097 ⟨trivial, a94096, trivial⟩

theorem a94098 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2352.g94098 ⟨trivial, a94097, trivial, trivial, trivial, trivial⟩

theorem a94099 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2352.g94099 ⟨a94098, trivial⟩

theorem a94100 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94100 ⟨trivial, a94099, trivial⟩

theorem a94101 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2352.g94101 ⟨trivial, trivial, trivial, trivial⟩

theorem a94102 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94102 ⟨trivial, a94101, trivial⟩

theorem a94103 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2352.g94103 ⟨trivial, a94102, trivial, trivial, trivial⟩

theorem a94104 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94104 ⟨trivial, a94103, trivial⟩

theorem a94105 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2352.g94105 ⟨trivial, a94104, a94100, trivial, trivial, trivial, a94095, trivial⟩

theorem a94106 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2352.g94106 ⟨a94105, a94092, a94080, a94064, trivial, trivial, a94063, trivial⟩

theorem a94107 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2352.g94107 ⟨a94106, a94039, a93987, trivial, trivial, a93919, trivial⟩

theorem a94108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2352.g94108 ⟨a94107, trivial, trivial⟩

theorem a94109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2352.g94109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2352.g94110 ⟨trivial, trivial, trivial, trivial, a94109, trivial⟩

theorem a94111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2352.g94111 ⟨a94110, trivial, trivial⟩

theorem a94112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2352.g94112 ⟨trivial, a94111, trivial⟩

theorem a94113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2352.g94113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94114 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2352.g94114 ⟨a94113, a94112, trivial⟩

theorem a94115 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2352.g94115 ⟨trivial, trivial, trivial, trivial⟩

theorem a94116 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2352.g94116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a94115, trivial⟩

theorem a94117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2352.g94117 ⟨a94116, trivial, a94114, trivial⟩

theorem a94118 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2352.g94118 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94119 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2352.g94119 ⟨a94118, trivial, trivial⟩

theorem a94120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94120 ⟨trivial, a94119, trivial⟩

theorem a94121 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2353.g94121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94122 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2353.g94122 ⟨a94121, trivial, trivial⟩

theorem a94123 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94123 ⟨trivial, a94122, trivial⟩

theorem a94124 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2353.g94124 ⟨trivial, a94123, trivial, trivial⟩

theorem a94125 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2353.g94125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94126 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2353.g94126 ⟨a94125, a94124, trivial⟩

theorem a94127 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2353.g94127 ⟨trivial, trivial, trivial⟩

theorem a94128 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94128 ⟨trivial, a94127, trivial⟩

theorem a94129 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2353.g94129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94130 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2353.g94130 ⟨a94129, a94128, trivial⟩

theorem a94131 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94131 ⟨trivial, a94130, trivial⟩

theorem a94132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2353.g94132 ⟨trivial, trivial, trivial, trivial⟩

theorem a94133 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94133 ⟨trivial, a94132, trivial⟩

theorem a94134 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2353.g94134 ⟨trivial, trivial, a94133, trivial⟩

theorem a94135 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2353.g94135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94136 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2353.g94136 ⟨a94135, trivial, trivial, a94134, trivial⟩

theorem a94137 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2353.g94137 ⟨trivial, trivial, trivial⟩

theorem a94138 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2353.g94138 ⟨trivial, trivial, trivial⟩

theorem a94139 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2353.g94139 ⟨trivial, trivial, a94138, trivial⟩

theorem a94140 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94140 ⟨trivial, a94139, trivial⟩

theorem a94141 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2353.g94141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94142 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block2353.g94142 ⟨a94141, a94140, trivial, trivial, a94137, trivial, trivial, trivial, trivial, a94136, trivial⟩

theorem a94143 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2353.g94143 ⟨a94142, a94131, a94126, a94120, trivial, trivial, a94117, trivial⟩

theorem a94144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2353.g94144 ⟨a94143, trivial, trivial⟩

theorem a94145 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94145 ⟨trivial, a94144, trivial⟩

theorem a94146 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2353.g94146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94147 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2353.g94147 ⟨a94146, trivial, trivial, trivial⟩

theorem a94148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2353.g94148 ⟨trivial, trivial, trivial⟩

theorem a94149 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94149 ⟨trivial, a94148, trivial⟩

theorem a94150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2353.g94150 ⟨trivial, a94149, trivial, trivial⟩

theorem a94151 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94151 ⟨trivial, a94150, trivial⟩

theorem a94152 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2353.g94152 ⟨trivial, a94151, trivial, trivial⟩

theorem a94153 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94153 ⟨trivial, a94152, trivial⟩

theorem a94154 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2353.g94154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94155 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2353.g94155 ⟨a94154, trivial, trivial⟩

theorem a94156 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94156 ⟨trivial, a94155, trivial⟩

theorem a94157 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2353.g94157 ⟨trivial, a94156, trivial, trivial⟩

theorem a94158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2353.g94158 ⟨trivial, trivial, trivial⟩

theorem a94159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2353.g94159 ⟨trivial, a94158, trivial⟩

theorem a94160 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2354.g94160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94161 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2354.g94161 ⟨a94160, a94159, trivial⟩

theorem a94162 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94162 ⟨trivial, a94161, trivial⟩

theorem a94163 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2354.g94163 ⟨trivial, trivial, trivial, trivial⟩

theorem a94164 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94164 ⟨trivial, a94163, trivial⟩

theorem a94165 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2354.g94165 ⟨trivial, a94164, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94166 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2354.g94166 ⟨a94165, a94162, trivial, trivial⟩

theorem a94167 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94167 ⟨trivial, a94166, trivial⟩

theorem a94168 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2354.g94168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94169 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94169 ⟨trivial, a94168, trivial⟩

theorem a94170 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 767 Block2354.g94170 ⟨trivial, a94169, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94171 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2354.g94171 ⟨a94170, a94167, trivial, a94157, a94153, trivial, trivial, a94147, trivial⟩

theorem a94172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2354.g94172 ⟨a94171, a94145, trivial, trivial⟩

theorem a94173 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2354.g94173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94174 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2354.g94174 ⟨a94173, trivial, trivial⟩

theorem a94175 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2354.g94175 ⟨trivial, trivial, trivial, trivial⟩

theorem a94176 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2354.g94176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a94175, trivial⟩

theorem a94177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2354.g94177 ⟨a94176, trivial, a94174, trivial⟩

theorem a94178 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2354.g94178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94179 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2354.g94179 ⟨a94178, trivial, trivial⟩

theorem a94180 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94180 ⟨trivial, a94179, trivial⟩

theorem a94181 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94181 ⟨trivial, a94180, trivial⟩

theorem a94182 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94182 ⟨trivial, a94181, trivial⟩

theorem a94183 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2354.g94183 ⟨trivial, trivial, trivial⟩

theorem a94184 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2354.g94184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94185 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2354.g94185 ⟨a94184, a94183, trivial⟩

theorem a94186 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94186 ⟨trivial, a94185, trivial⟩

theorem a94187 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2354.g94187 ⟨trivial, trivial, trivial, trivial⟩

theorem a94188 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2354.g94188 ⟨trivial, trivial, trivial, a94187, trivial⟩

theorem a94189 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2354.g94189 ⟨trivial, trivial, trivial, trivial⟩

theorem a94190 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94190 ⟨trivial, a94189, trivial⟩

theorem a94191 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2354.g94191 ⟨trivial, a94190, trivial, trivial, trivial, trivial, trivial, trivial, a94188, trivial⟩

theorem a94192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2354.g94192 ⟨a94191, a94186, a94182, trivial, trivial, trivial, a94177, trivial⟩

theorem a94193 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2354.g94193 ⟨a94192, trivial, trivial⟩

theorem a94194 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2354.g94194 ⟨trivial, a94193, trivial⟩

theorem a94195 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2354.g94195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94196 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2354.g94196 ⟨a94195, trivial, trivial, trivial⟩

theorem a94197 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2354.g94197 ⟨trivial, trivial, trivial⟩

theorem a94198 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2354.g94198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94199 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2354.g94199 ⟨a94198, a94197, trivial⟩

theorem a94200 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94200 ⟨trivial, a94199, trivial⟩

theorem a94201 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2355.g94201 ⟨trivial, trivial, trivial, trivial⟩

theorem a94202 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94202 ⟨trivial, a94201, trivial⟩

theorem a94203 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2355.g94203 ⟨trivial, a94202, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94204 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2355.g94204 ⟨a94203, a94200, trivial, trivial⟩

theorem a94205 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94205 ⟨trivial, a94204, trivial⟩

theorem a94206 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2355.g94206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94207 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2355.g94207 ⟨a94206, a94205, trivial, trivial, trivial, trivial, a94196, trivial⟩

theorem a94208 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2355.g94208 ⟨a94207, a94194, trivial, trivial⟩

theorem a94209 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94209 ⟨trivial, a94208, trivial⟩

theorem a94210 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2355.g94210 ⟨trivial, trivial, trivial, trivial⟩

theorem a94211 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2355.g94211 ⟨trivial, trivial, trivial, trivial⟩

theorem a94212 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2355.g94212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94213 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 79 Block2355.g94213 ⟨a94212, trivial, a94211, a94210, trivial, trivial, trivial, trivial, trivial⟩

theorem a94214 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2355.g94214 ⟨a94213, trivial, trivial, trivial⟩

theorem a94215 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94215 ⟨trivial, a94214, trivial⟩

theorem a94216 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2355.g94216 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94217 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94217 ⟨trivial, a94216, trivial⟩

theorem a94218 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2355.g94218 ⟨trivial, a94217, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94219 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2355.g94219 ⟨a94218, a94215, trivial, trivial, trivial⟩

theorem a94220 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2355.g94220 ⟨trivial, trivial, trivial⟩

theorem a94221 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2355.g94221 ⟨trivial, trivial, trivial⟩

theorem a94222 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94222 ⟨trivial, a94221, trivial⟩

theorem a94223 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2355.g94223 ⟨trivial, a94222, a94220, trivial⟩

theorem a94224 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2355.g94224 ⟨trivial, trivial, trivial, trivial⟩

theorem a94225 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2355.g94225 ⟨trivial, trivial, a94224, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2355.g94226 ⟨a94225, trivial, a94223, trivial, trivial⟩

theorem a94227 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94227 ⟨trivial, a94226, trivial⟩

theorem a94228 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2355.g94228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94229 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2355.g94229 ⟨a94228, a94227, trivial, trivial, trivial⟩

theorem a94230 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94230 ⟨trivial, a94229, trivial⟩

theorem a94231 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94231 ⟨trivial, a94230, trivial⟩

theorem a94232 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2355.g94232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94233 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2355.g94233 ⟨a94232, trivial, trivial, trivial⟩

theorem a94234 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94234 ⟨trivial, a94233, trivial⟩

theorem a94235 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2355.g94235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94236 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2355.g94236 ⟨a94235, a94234, trivial, trivial, trivial⟩

theorem a94237 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2355.g94237 ⟨trivial, a94236, trivial⟩

theorem a94238 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2355.g94238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94239 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2355.g94239 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
