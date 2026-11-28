module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0628
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0629
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0630
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0631
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0156

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a25120 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0628.g25120 ⟨trivial, trivial, trivial⟩

theorem a25121 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0628.g25121 ⟨trivial, trivial, trivial⟩

theorem a25122 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25122 ⟨trivial, a25121, trivial⟩

theorem a25123 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0628.g25123 ⟨trivial, a25122, a25120, trivial⟩

theorem a25124 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25124 ⟨trivial, a25123, trivial⟩

theorem a25125 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0628.g25125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25126 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 102 Block0628.g25126 ⟨a25125, a25124, trivial, trivial, a25119, a25115, trivial, trivial, a25114, trivial⟩

theorem a25127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0628.g25127 ⟨a25126, a25113, a25101, trivial, trivial, a25093, trivial⟩

theorem a25128 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0628.g25128 ⟨a25127, trivial, trivial⟩

theorem a25129 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0628.g25129 ⟨trivial, trivial, trivial, trivial⟩

theorem a25130 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25130 ⟨trivial, a25129, trivial⟩

theorem a25131 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0628.g25131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0628.g25132 ⟨a25131, trivial, a25130, trivial⟩

theorem a25133 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0628.g25133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25134 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0628.g25134 ⟨a25133, trivial, trivial⟩

theorem a25135 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25135 ⟨trivial, a25134, trivial⟩

theorem a25136 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0628.g25136 ⟨trivial, a25135, trivial, trivial⟩

theorem a25137 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0628.g25137 ⟨trivial, trivial, a25136, trivial⟩

theorem a25138 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0628.g25138 ⟨trivial, trivial, trivial⟩

theorem a25139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0628.g25139 ⟨trivial, a25138, trivial, trivial⟩

theorem a25140 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25140 ⟨trivial, a25139, trivial⟩

theorem a25141 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0628.g25141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25142 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0628.g25142 ⟨a25141, a25140, trivial⟩

theorem a25143 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25143 ⟨trivial, a25142, trivial⟩

theorem a25144 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0628.g25144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0628.g25145 ⟨trivial, trivial, trivial, trivial⟩

theorem a25146 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25146 ⟨trivial, a25145, trivial⟩

theorem a25147 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0628.g25147 ⟨trivial, a25146, trivial, trivial⟩

theorem a25148 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0628.g25148 ⟨trivial, trivial, a25147, trivial⟩

theorem a25149 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0628.g25149 ⟨trivial, trivial, trivial, trivial⟩

theorem a25150 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25150 ⟨trivial, a25149, trivial⟩

theorem a25151 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 734 Block0628.g25151 ⟨trivial, a25150, trivial, trivial, a25148, trivial, trivial, trivial, trivial, a25144, trivial⟩

theorem a25152 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0628.g25152 ⟨a25151, a25143, a25137, trivial, trivial, a25132, trivial⟩

theorem a25153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0628.g25153 ⟨a25152, trivial, trivial⟩

theorem a25154 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25154 ⟨trivial, a25153, trivial⟩

theorem a25155 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0628.g25155 ⟨trivial, trivial, trivial, trivial⟩

theorem a25156 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25156 ⟨trivial, a25155, trivial⟩

theorem a25157 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0628.g25157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0628.g25158 ⟨a25157, a25156, trivial⟩

theorem a25159 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0628.g25159 ⟨trivial, a25158, trivial⟩

theorem a25160 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0629.g25160 ⟨trivial, trivial, trivial, trivial⟩

theorem a25161 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25161 ⟨trivial, a25160, trivial⟩

theorem a25162 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0629.g25162 ⟨trivial, a25161, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0629.g25163 ⟨a25162, a25159, trivial, trivial⟩

theorem a25164 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0629.g25164 ⟨trivial, trivial, trivial⟩

theorem a25165 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0629.g25165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25166 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0629.g25166 ⟨a25165, a25164, trivial⟩

theorem a25167 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25167 ⟨trivial, a25166, trivial⟩

theorem a25168 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0629.g25168 ⟨trivial, trivial, trivial, trivial⟩

theorem a25169 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25169 ⟨trivial, a25168, trivial⟩

theorem a25170 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0629.g25170 ⟨trivial, a25169, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25171 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0629.g25171 ⟨a25170, a25167, trivial, trivial⟩

theorem a25172 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25172 ⟨trivial, a25171, trivial⟩

theorem a25173 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0629.g25173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25174 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25174 ⟨trivial, a25173, trivial⟩

theorem a25175 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0629.g25175 ⟨trivial, a25174, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25176 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0629.g25176 ⟨a25175, a25172, trivial, trivial, trivial, trivial, a25163, trivial⟩

theorem a25177 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0629.g25177 ⟨a25176, a25154, a25128, trivial⟩

theorem a25178 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0629.g25178 ⟨trivial, trivial, trivial⟩

theorem a25179 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0629.g25179 ⟨trivial, trivial, trivial, trivial⟩

theorem a25180 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0629.g25180 ⟨trivial, trivial, trivial⟩

theorem a25181 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0629.g25181 ⟨trivial, trivial, trivial⟩

theorem a25182 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25182 ⟨trivial, a25181, trivial⟩

theorem a25183 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0629.g25183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25184 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0629.g25184 ⟨a25183, a25182, a25180, trivial, trivial, a25179, trivial⟩

theorem a25185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0629.g25185 ⟨a25184, a25178, trivial⟩

theorem a25186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25186 ⟨trivial, a25185, trivial⟩

theorem a25187 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0629.g25187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25188 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0629.g25188 ⟨a25187, trivial, trivial⟩

theorem a25189 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0629.g25189 ⟨trivial, trivial, trivial, trivial⟩

theorem a25190 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25190 ⟨trivial, a25189, trivial⟩

theorem a25191 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0629.g25191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25192 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0629.g25192 ⟨a25191, a25190, trivial, trivial, trivial, a25188, trivial⟩

theorem a25193 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0629.g25193 ⟨a25192, a25186, trivial, trivial⟩

theorem a25194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0629.g25194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25195 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0629.g25195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25196 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0629.g25196 ⟨trivial, a25195, trivial⟩

theorem a25197 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0629.g25197 ⟨trivial, a25196, trivial, trivial, a25194, trivial⟩

theorem a25198 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0629.g25198 ⟨a25197, a25193, trivial⟩

theorem a25199 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0629.g25199 ⟨trivial, trivial, trivial⟩

theorem a25200 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0630.g25200 ⟨trivial, trivial, trivial⟩

theorem a25201 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0630.g25201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25202 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0630.g25202 ⟨a25201, a25200, trivial, trivial, trivial, trivial⟩

theorem a25203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0630.g25203 ⟨a25202, a25199, trivial⟩

theorem a25204 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0630.g25204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0630.g25205 ⟨a25204, trivial, trivial, trivial⟩

theorem a25206 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0630.g25206 ⟨trivial, trivial, trivial, trivial⟩

theorem a25207 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25207 ⟨trivial, a25206, trivial⟩

theorem a25208 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25208 ⟨trivial, a25207, trivial⟩

theorem a25209 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25209 ⟨trivial, a25208, trivial⟩

theorem a25210 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0630.g25210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25211 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0630.g25211 ⟨a25210, trivial, trivial⟩

theorem a25212 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25212 ⟨trivial, a25211, trivial⟩

theorem a25213 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0630.g25213 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25214 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0630.g25214 ⟨trivial, trivial, trivial⟩

theorem a25215 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0630.g25215 ⟨trivial, a25214, trivial, trivial, trivial, trivial, trivial, a25213, trivial⟩

theorem a25216 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0630.g25216 ⟨a25215, a25212, a25209, trivial, trivial, a25205, trivial⟩

theorem a25217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0630.g25217 ⟨a25216, a25203, trivial⟩

theorem a25218 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25218 ⟨trivial, a25217, trivial⟩

theorem a25219 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0630.g25219 ⟨trivial, trivial, trivial⟩

theorem a25220 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0630.g25220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25221 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0630.g25221 ⟨a25220, a25219, trivial⟩

theorem a25222 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0630.g25222 ⟨trivial, trivial, trivial⟩

theorem a25223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0630.g25223 ⟨trivial, trivial, trivial⟩

theorem a25224 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25224 ⟨trivial, a25223, trivial⟩

theorem a25225 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0630.g25225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25226 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0630.g25226 ⟨a25225, a25224, a25222, trivial⟩

theorem a25227 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25227 ⟨trivial, a25226, trivial⟩

theorem a25228 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0630.g25228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25229 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25229 ⟨trivial, a25228, trivial⟩

theorem a25230 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0630.g25230 ⟨trivial, a25229, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25231 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0630.g25231 ⟨a25230, a25227, trivial, trivial, trivial, a25221, trivial⟩

theorem a25232 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0630.g25232 ⟨a25231, a25218, trivial, trivial⟩

theorem a25233 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0630.g25233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25234 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0630.g25234 ⟨a25233, trivial, trivial⟩

theorem a25235 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25235 ⟨trivial, a25234, trivial⟩

theorem a25236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0630.g25236 ⟨trivial, a25235, trivial, trivial, trivial⟩

theorem a25237 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0630.g25237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25238 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0630.g25238 ⟨a25237, trivial, trivial, trivial⟩

theorem a25239 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0630.g25239 ⟨trivial, a25238, trivial⟩

theorem a25240 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0631.g25240 ⟨trivial, a25239, trivial, trivial, trivial⟩

theorem a25241 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25241 ⟨trivial, a25240, trivial⟩

theorem a25242 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0631.g25242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0631.g25243 ⟨a25242, a25241, trivial, trivial, a25236, trivial⟩

theorem a25244 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0631.g25244 ⟨a25243, a25232, trivial⟩

theorem a25245 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25245 ⟨trivial, trivial, trivial, trivial⟩

theorem a25246 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25246 ⟨trivial, a25245, trivial⟩

theorem a25247 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25247 ⟨trivial, a25246, trivial⟩

theorem a25248 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0631.g25248 ⟨a25247, a25244, trivial⟩

theorem a25249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25249 ⟨trivial, trivial, trivial, trivial⟩

theorem a25250 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25250 ⟨trivial, a25249, trivial⟩

theorem a25251 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25251 ⟨trivial, trivial, trivial, trivial⟩

theorem a25252 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25252 ⟨trivial, a25251, trivial⟩

theorem a25253 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25253 ⟨trivial, a25252, trivial⟩

theorem a25254 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0631.g25254 ⟨trivial, a25253, a25250, trivial⟩

theorem a25255 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0631.g25255 ⟨a25254, a25248, a25198, trivial⟩

theorem a25256 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25256 ⟨trivial, trivial, trivial, trivial⟩

theorem a25257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0631.g25257 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25258 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0631.g25258 ⟨a25257, a25256, trivial⟩

theorem a25259 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0631.g25259 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25260 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0631.g25260 ⟨a25259, a25258, trivial⟩

theorem a25261 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25261 ⟨trivial, trivial, trivial, trivial⟩

theorem a25262 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0631.g25262 ⟨trivial, trivial, trivial⟩

theorem a25263 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25263 ⟨trivial, a25262, trivial⟩

theorem a25264 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0631.g25264 ⟨trivial, a25263, a25261, trivial⟩

theorem a25265 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25265 ⟨trivial, trivial, trivial, trivial⟩

theorem a25266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0631.g25266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25267 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0631.g25267 ⟨a25266, a25265, trivial⟩

theorem a25268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25268 ⟨trivial, trivial, trivial, trivial⟩

theorem a25269 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25269 ⟨trivial, trivial, trivial, trivial⟩

theorem a25270 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25270 ⟨trivial, a25269, trivial⟩

theorem a25271 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0631.g25271 ⟨trivial, a25270, trivial, trivial, trivial, a25268, trivial⟩

theorem a25272 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0631.g25272 ⟨a25271, a25267, trivial⟩

theorem a25273 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25273 ⟨trivial, a25272, trivial⟩

theorem a25274 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25274 ⟨trivial, trivial, trivial, trivial⟩

theorem a25275 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25275 ⟨trivial, trivial, trivial, trivial⟩

theorem a25276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0631.g25276 ⟨trivial, trivial, trivial, trivial⟩

theorem a25277 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25277 ⟨trivial, a25276, trivial⟩

theorem a25278 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0631.g25278 ⟨trivial, a25277, a25275, trivial⟩

theorem a25279 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0631.g25279 ⟨trivial, a25278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
