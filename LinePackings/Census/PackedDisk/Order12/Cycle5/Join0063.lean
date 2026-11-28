module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0252
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0253
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0254
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0255
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0062

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a10080 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0252.g10080 ⟨a10079, a10069, trivial⟩

theorem a10081 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10081 ⟨trivial, a10080, trivial⟩

theorem a10082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0252.g10082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10083 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0252.g10083 ⟨a10082, trivial, trivial⟩

theorem a10084 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0252.g10084 ⟨trivial, trivial, a10083, trivial⟩

theorem a10085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0252.g10085 ⟨trivial, trivial, trivial, trivial⟩

theorem a10086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10086 ⟨trivial, a10085, trivial⟩

theorem a10087 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0252.g10087 ⟨a10086, trivial⟩

theorem a10088 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0252.g10088 ⟨trivial, trivial, trivial, trivial⟩

theorem a10089 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0252.g10089 ⟨a10088, trivial⟩

theorem a10090 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0252.g10090 ⟨a10089, trivial⟩

theorem a10091 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0252.g10091 ⟨trivial, a10090, a10087, trivial⟩

theorem a10092 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0252.g10092 ⟨trivial, trivial, a10091, trivial⟩

theorem a10093 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0252.g10093 ⟨trivial, trivial, trivial⟩

theorem a10094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10094 ⟨trivial, a10093, trivial⟩

theorem a10095 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0252.g10095 ⟨trivial, a10094, trivial, trivial⟩

theorem a10096 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10096 ⟨trivial, a10095, trivial⟩

theorem a10097 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0252.g10097 ⟨trivial, trivial, a10096, trivial⟩

theorem a10098 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0252.g10098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0252.g10099 ⟨a10098, trivial, trivial, trivial, trivial⟩

theorem a10100 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0252.g10100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0252.g10101 ⟨a10100, a10099, trivial⟩

theorem a10102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0252.g10102 ⟨trivial, trivial, trivial, trivial⟩

theorem a10103 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0252.g10103 ⟨trivial, trivial, trivial, trivial, a10102, trivial⟩

theorem a10104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0252.g10104 ⟨a10103, a10101, trivial⟩

theorem a10105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10105 ⟨trivial, a10104, trivial⟩

theorem a10106 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0252.g10106 ⟨trivial, trivial, trivial⟩

theorem a10107 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10107 ⟨trivial, a10106, trivial⟩

theorem a10108 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0252.g10108 ⟨trivial, trivial, trivial, trivial⟩

theorem a10109 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10109 ⟨trivial, a10108, trivial⟩

theorem a10110 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0252.g10110 ⟨trivial, a10109, trivial, trivial, trivial, a10107, trivial⟩

theorem a10111 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0252.g10111 ⟨a10110, a10105, trivial, trivial⟩

theorem a10112 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0252.g10112 ⟨trivial, trivial, trivial⟩

theorem a10113 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10113 ⟨trivial, a10112, trivial⟩

theorem a10114 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0252.g10114 ⟨trivial, a10113, trivial, trivial⟩

theorem a10115 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10115 ⟨trivial, a10114, trivial⟩

theorem a10116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0252.g10116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10117 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0252.g10117 ⟨trivial, trivial, trivial, trivial, trivial, a10116, trivial⟩

theorem a10118 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0252.g10118 ⟨a10117, a10115, a10111, trivial⟩

theorem a10119 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0252.g10119 ⟨trivial, a10118, trivial⟩

theorem a10120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0253.g10120 ⟨trivial, trivial, trivial⟩

theorem a10121 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10121 ⟨trivial, a10120, trivial⟩

theorem a10122 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0253.g10122 ⟨trivial, a10121, trivial, trivial⟩

theorem a10123 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0253.g10123 ⟨trivial, trivial, trivial, a10122, trivial⟩

theorem a10124 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0253.g10124 ⟨trivial, trivial, trivial, trivial⟩

theorem a10125 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0253.g10125 ⟨trivial, trivial, a10124, trivial⟩

theorem a10126 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0253.g10126 ⟨trivial, trivial, trivial⟩

theorem a10127 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10127 ⟨trivial, a10126, trivial⟩

theorem a10128 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10128 ⟨trivial, a10127, trivial⟩

theorem a10129 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0253.g10129 ⟨trivial, a10128, trivial, trivial, trivial⟩

theorem a10130 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0253.g10130 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10131 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10131 ⟨trivial, a10130, trivial⟩

theorem a10132 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0253.g10132 ⟨trivial, a10131, trivial, a10129, trivial⟩

theorem a10133 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10133 ⟨trivial, a10132, trivial⟩

theorem a10134 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0253.g10134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10135 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0253.g10135 ⟨a10134, a10133, a10125, trivial, trivial, trivial, trivial, a10123, trivial⟩

theorem a10136 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0253.g10136 ⟨a10135, a10119, a10097, a10092, trivial, trivial, a10084, trivial⟩

theorem a10137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0253.g10137 ⟨a10136, a10081, trivial, trivial, a10055, trivial⟩

theorem a10138 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0253.g10138 ⟨a10137, trivial, trivial⟩

theorem a10139 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0253.g10139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0253.g10140 ⟨a10139, trivial, trivial⟩

theorem a10141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0253.g10141 ⟨trivial, trivial, a10140, trivial⟩

theorem a10142 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0253.g10142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0253.g10143 ⟨a10142, trivial, trivial, trivial, trivial, trivial⟩

theorem a10144 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0253.g10144 ⟨a10143, trivial, trivial⟩

theorem a10145 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0253.g10145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10146 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0253.g10146 ⟨a10145, a10144, trivial⟩

theorem a10147 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10147 ⟨trivial, a10146, trivial⟩

theorem a10148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0253.g10148 ⟨trivial, trivial, trivial⟩

theorem a10149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10149 ⟨trivial, a10148, trivial⟩

theorem a10150 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0253.g10150 ⟨trivial, a10149, trivial, trivial⟩

theorem a10151 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0253.g10151 ⟨trivial, trivial, trivial, a10150, trivial⟩

theorem a10152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0253.g10152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0253.g10153 ⟨a10152, trivial, trivial⟩

theorem a10154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10154 ⟨trivial, a10153, trivial⟩

theorem a10155 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0253.g10155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10156 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0253.g10156 ⟨a10155, a10154, trivial, trivial⟩

theorem a10157 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10157 ⟨trivial, a10156, trivial⟩

theorem a10158 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10158 ⟨trivial, a10157, trivial⟩

theorem a10159 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0253.g10159 ⟨trivial, a10158, trivial⟩

theorem a10160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0254.g10160 ⟨trivial, trivial, trivial⟩

theorem a10161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10161 ⟨trivial, a10160, trivial⟩

theorem a10162 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0254.g10162 ⟨trivial, a10161, trivial, trivial⟩

theorem a10163 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0254.g10163 ⟨trivial, trivial, a10162, trivial⟩

theorem a10164 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10164 ⟨trivial, a10163, trivial⟩

theorem a10165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0254.g10165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10166 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0254.g10166 ⟨trivial, trivial, a10165, trivial⟩

theorem a10167 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10167 ⟨trivial, a10166, trivial⟩

theorem a10168 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10168 ⟨trivial, a10167, trivial⟩

theorem a10169 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 447 Block0254.g10169 ⟨trivial, trivial, a10168, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10170 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0254.g10170 ⟨a10169, a10164, a10159, trivial, trivial, trivial, trivial, a10151, trivial⟩

theorem a10171 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0254.g10171 ⟨a10170, a10147, trivial, trivial, a10141, trivial⟩

theorem a10172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0254.g10172 ⟨a10171, trivial, trivial⟩

theorem a10173 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10173 ⟨trivial, a10172, trivial⟩

theorem a10174 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0254.g10174 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10175 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0254.g10175 ⟨a10174, trivial, trivial, trivial⟩

theorem a10176 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10176 ⟨trivial, a10175, trivial⟩

theorem a10177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10177 ⟨trivial, a10176, trivial⟩

theorem a10178 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0254.g10178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10179 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0254.g10179 ⟨a10178, trivial, trivial, a10177, trivial⟩

theorem a10180 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0254.g10180 ⟨a10179, trivial, trivial⟩

theorem a10181 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0254.g10181 ⟨trivial, trivial, trivial, trivial⟩

theorem a10182 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0254.g10182 ⟨trivial, trivial, trivial, trivial, a10181, trivial⟩

theorem a10183 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0254.g10183 ⟨a10182, a10180, trivial⟩

theorem a10184 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10184 ⟨trivial, a10183, trivial⟩

theorem a10185 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0254.g10185 ⟨trivial, trivial, trivial, trivial⟩

theorem a10186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0254.g10186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10187 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0254.g10187 ⟨a10186, trivial, trivial⟩

theorem a10188 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0254.g10188 ⟨trivial, trivial, a10187, trivial⟩

theorem a10189 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10189 ⟨trivial, a10188, trivial⟩

theorem a10190 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0254.g10190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10191 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0254.g10191 ⟨trivial, a10190, trivial⟩

theorem a10192 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0254.g10192 ⟨trivial, a10191, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10193 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0254.g10193 ⟨a10192, a10189, trivial, trivial, trivial, trivial, a10185, trivial⟩

theorem a10194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0254.g10194 ⟨a10193, a10184, trivial, trivial⟩

theorem a10195 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0254.g10195 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10196 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0254.g10196 ⟨a10195, trivial, trivial⟩

theorem a10197 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0254.g10197 ⟨trivial, trivial, a10196, trivial⟩

theorem a10198 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0254.g10198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10199 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0254.g10199 ⟨a10198, trivial, trivial, trivial⟩

theorem a10200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10200 ⟨trivial, a10199, trivial⟩

theorem a10201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10201 ⟨trivial, a10200, trivial⟩

theorem a10202 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0255.g10202 ⟨trivial, trivial, trivial⟩

theorem a10203 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10203 ⟨trivial, a10202, trivial⟩

theorem a10204 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0255.g10204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10205 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0255.g10205 ⟨a10204, a10203, trivial, trivial, a10201, trivial⟩

theorem a10206 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0255.g10206 ⟨a10205, trivial, trivial⟩

theorem a10207 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0255.g10207 ⟨trivial, trivial, trivial, trivial⟩

theorem a10208 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0255.g10208 ⟨trivial, trivial, trivial, trivial, a10207, trivial⟩

theorem a10209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0255.g10209 ⟨a10208, a10206, trivial⟩

theorem a10210 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10210 ⟨trivial, a10209, trivial⟩

theorem a10211 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0255.g10211 ⟨trivial, trivial, trivial, trivial⟩

theorem a10212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0255.g10212 ⟨trivial, trivial, trivial⟩

theorem a10213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10213 ⟨trivial, a10212, trivial⟩

theorem a10214 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10214 ⟨trivial, a10213, trivial⟩

theorem a10215 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0255.g10215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10216 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0255.g10216 ⟨a10215, a10214, trivial, trivial⟩

theorem a10217 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0255.g10217 ⟨trivial, trivial, a10216, trivial⟩

theorem a10218 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10218 ⟨trivial, a10217, trivial⟩

theorem a10219 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0255.g10219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10220 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10220 ⟨trivial, a10219, trivial⟩

theorem a10221 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0255.g10221 ⟨trivial, a10220, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10222 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0255.g10222 ⟨a10221, a10218, trivial, trivial, trivial, a10211, trivial⟩

theorem a10223 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0255.g10223 ⟨a10222, a10210, trivial, trivial⟩

theorem a10224 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10224 ⟨trivial, a10223, trivial⟩

theorem a10225 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0255.g10225 ⟨trivial, trivial, trivial⟩

theorem a10226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0255.g10226 ⟨trivial, trivial, a10225, trivial⟩

theorem a10227 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10227 ⟨trivial, a10226, trivial⟩

theorem a10228 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0255.g10228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10229 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0255.g10229 ⟨a10228, a10227, trivial, trivial, trivial⟩

theorem a10230 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0255.g10230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10231 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0255.g10231 ⟨a10230, trivial, trivial⟩

theorem a10232 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0255.g10232 ⟨trivial, trivial, a10231, trivial⟩

theorem a10233 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10233 ⟨trivial, a10232, trivial⟩

theorem a10234 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0255.g10234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10235 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0255.g10235 ⟨a10234, a10233, trivial, trivial, trivial⟩

theorem a10236 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10236 ⟨trivial, a10235, trivial⟩

theorem a10237 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0255.g10237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10238 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0255.g10238 ⟨trivial, a10237, trivial⟩

theorem a10239 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0255.g10239 ⟨trivial, a10238, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
