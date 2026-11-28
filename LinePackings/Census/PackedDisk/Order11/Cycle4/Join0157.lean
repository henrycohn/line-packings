module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0628
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0629
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0630
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0631
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0156

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a25120 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25120 ⟨trivial, a25119, trivial⟩

theorem a25121 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25121 ⟨trivial, a25120, trivial⟩

theorem a25122 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25123 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25123 ⟨trivial, a25122, trivial⟩

theorem a25124 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25124 ⟨trivial, a25123, trivial⟩

theorem a25125 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25125 ⟨trivial, a25124, trivial⟩

theorem a25126 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0628.g25126 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25127 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0628.g25127 ⟨a25126, a25125, trivial, trivial, a25121, trivial⟩

theorem a25128 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25128 ⟨a25127, a25117, a25112, trivial⟩

theorem a25129 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0628.g25129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25130 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0628.g25130 ⟨a25129, trivial, trivial, trivial⟩

theorem a25131 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0628.g25131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25132 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0628.g25132 ⟨a25131, trivial, trivial, trivial, trivial⟩

theorem a25133 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25133 ⟨trivial, a25132, trivial⟩

theorem a25134 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0628.g25134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25135 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0628.g25135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25134, trivial⟩

theorem a25136 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0628.g25136 ⟨a25135, a25133, trivial, trivial, trivial, a25130, trivial⟩

theorem a25137 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25137 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25138 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25138 ⟨trivial, a25137, trivial⟩

theorem a25139 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0628.g25139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25140 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0628.g25140 ⟨a25139, a25138, trivial, trivial, trivial⟩

theorem a25141 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25141 ⟨trivial, a25140, trivial⟩

theorem a25142 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0628.g25142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25143 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0628.g25143 ⟨trivial, trivial, trivial⟩

theorem a25144 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0628.g25144 ⟨trivial, a25143, trivial, trivial, trivial, trivial, a25142, trivial⟩

theorem a25145 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25145 ⟨a25144, a25141, a25136, trivial⟩

theorem a25146 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25146 ⟨trivial, a25145, trivial⟩

theorem a25147 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25148 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0628.g25148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25147, trivial⟩

theorem a25149 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0628.g25149 ⟨trivial, trivial, a25148, trivial⟩

theorem a25150 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0628.g25150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25151 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0628.g25151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25152 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25152 ⟨trivial, a25151, trivial⟩

theorem a25153 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0628.g25153 ⟨trivial, a25152, trivial, a25150, trivial⟩

theorem a25154 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25154 ⟨trivial, a25153, trivial⟩

theorem a25155 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0628.g25155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25156 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0628.g25156 ⟨a25155, a25154, trivial, trivial, trivial, trivial, a25149, trivial⟩

theorem a25157 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0628.g25157 ⟨a25156, a25146, trivial, trivial, trivial, trivial, trivial⟩

theorem a25158 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0628.g25158 ⟨a25157, a25128, trivial, trivial⟩

theorem a25159 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0628.g25159 ⟨trivial, trivial, trivial, trivial⟩

theorem a25160 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25160 ⟨trivial, a25159, trivial⟩

theorem a25161 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0629.g25161 ⟨trivial, a25160, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25162 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0629.g25162 ⟨a25161, trivial, trivial, trivial⟩

theorem a25163 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25163 ⟨trivial, trivial, trivial, trivial⟩

theorem a25164 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0629.g25164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25165 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25165 ⟨trivial, a25164, trivial⟩

theorem a25166 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25166 ⟨trivial, a25165, trivial⟩

theorem a25167 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0629.g25167 ⟨trivial, a25166, trivial, trivial, trivial⟩

theorem a25168 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0629.g25168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25169 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0629.g25169 ⟨trivial, trivial, a25168, trivial⟩

theorem a25170 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25170 ⟨trivial, a25169, trivial⟩

theorem a25171 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0629.g25171 ⟨trivial, a25170, trivial, trivial, trivial, trivial⟩

theorem a25172 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25172 ⟨trivial, a25171, trivial⟩

theorem a25173 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0629.g25173 ⟨trivial, a25172, trivial, trivial, trivial, trivial, trivial, a25167, trivial⟩

theorem a25174 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0629.g25174 ⟨a25173, a25163, trivial, a25162, trivial⟩

theorem a25175 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0629.g25175 ⟨a25174, a25158, trivial⟩

theorem a25176 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25176 ⟨trivial, trivial, trivial, trivial⟩

theorem a25177 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0629.g25177 ⟨a25176, trivial⟩

theorem a25178 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0629.g25178 ⟨a25177, trivial, trivial⟩

theorem a25179 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25179 ⟨trivial, trivial, trivial, trivial⟩

theorem a25180 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0629.g25180 ⟨trivial, trivial, trivial⟩

theorem a25181 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25181 ⟨trivial, a25180, trivial⟩

theorem a25182 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25183 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25183 ⟨trivial, a25182, trivial⟩

theorem a25184 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25184 ⟨trivial, a25183, trivial⟩

theorem a25185 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0629.g25185 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25186 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0629.g25186 ⟨a25185, trivial, trivial, trivial, a25184, trivial⟩

theorem a25187 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0629.g25187 ⟨a25186, a25181, trivial, a25179, trivial⟩

theorem a25188 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0629.g25188 ⟨trivial, trivial, trivial⟩

theorem a25189 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25189 ⟨trivial, trivial, trivial, trivial⟩

theorem a25190 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25190 ⟨trivial, trivial, trivial, trivial⟩

theorem a25191 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0629.g25191 ⟨trivial, trivial, a25190, trivial⟩

theorem a25192 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25192 ⟨trivial, trivial, trivial, trivial⟩

theorem a25193 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0629.g25193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25194 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0629.g25194 ⟨a25193, trivial, trivial, trivial, trivial, a25192, trivial⟩

theorem a25195 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25196 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25196 ⟨trivial, a25195, trivial⟩

theorem a25197 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0629.g25197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25198 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0629.g25198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25197, trivial⟩

theorem a25199 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0629.g25199 ⟨a25198, a25196, trivial, a25194, trivial⟩

theorem a25200 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25200 ⟨trivial, a25199, trivial⟩

theorem a25201 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0630.g25201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25202 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0630.g25202 ⟨trivial, trivial, trivial, a25201, trivial⟩

theorem a25203 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25203 ⟨trivial, trivial, trivial, trivial⟩

theorem a25204 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0630.g25204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25205 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0630.g25205 ⟨trivial, trivial, trivial, trivial, a25204, trivial⟩

theorem a25206 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25206 ⟨trivial, a25205, trivial⟩

theorem a25207 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25208 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0630.g25208 ⟨a25207, a25206, a25203, trivial, trivial, trivial, a25202, trivial⟩

theorem a25209 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0630.g25209 ⟨a25208, a25200, a25191, a25189, trivial, trivial, trivial⟩

theorem a25210 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0630.g25210 ⟨a25209, a25188, a25187, trivial, trivial⟩

theorem a25211 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25212 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0630.g25212 ⟨a25211, trivial, trivial, trivial⟩

theorem a25213 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0630.g25213 ⟨trivial, trivial, trivial⟩

theorem a25214 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25215 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0630.g25215 ⟨a25214, trivial, trivial, trivial, a25213, trivial⟩

theorem a25216 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25217 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0630.g25217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25216, trivial⟩

theorem a25218 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0630.g25218 ⟨a25217, trivial, a25215, trivial⟩

theorem a25219 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0630.g25219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25220 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25221 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0630.g25221 ⟨a25220, trivial, trivial, a25219, trivial⟩

theorem a25222 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25222 ⟨trivial, a25221, trivial⟩

theorem a25223 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25223 ⟨trivial, a25222, trivial⟩

theorem a25224 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0630.g25224 ⟨trivial, trivial, trivial⟩

theorem a25225 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25226 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0630.g25226 ⟨a25225, trivial, trivial, trivial, a25224, trivial⟩

theorem a25227 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25228 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25228 ⟨trivial, a25227, trivial⟩

theorem a25229 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25230 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0630.g25230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25229, trivial⟩

theorem a25231 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0630.g25231 ⟨a25230, a25228, trivial, a25226, trivial⟩

theorem a25232 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25232 ⟨trivial, a25231, trivial⟩

theorem a25233 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25234 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0630.g25234 ⟨trivial, trivial, trivial, a25233, trivial⟩

theorem a25235 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0630.g25235 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25236 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25236 ⟨trivial, a25235, trivial⟩

theorem a25237 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25237 ⟨trivial, a25236, trivial⟩

theorem a25238 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0630.g25238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25239 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25239 ⟨trivial, a25238, trivial⟩

theorem a25240 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0631.g25240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25241 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0631.g25241 ⟨a25240, a25239, a25237, trivial, trivial, trivial, a25234, trivial⟩

theorem a25242 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0631.g25242 ⟨a25241, a25232, a25223, trivial, trivial, trivial, a25218, trivial⟩

theorem a25243 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0631.g25243 ⟨a25242, a25212, trivial, trivial⟩

theorem a25244 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25245 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0631.g25245 ⟨a25244, trivial, trivial, trivial⟩

theorem a25246 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25246 ⟨trivial, a25245, trivial⟩

theorem a25247 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0631.g25247 ⟨a25246, a25243, trivial⟩

theorem a25248 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0631.g25248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25249 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0631.g25249 ⟨a25248, trivial, trivial, trivial, trivial⟩

theorem a25250 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25251 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25251 ⟨trivial, trivial, a25250, trivial⟩

theorem a25252 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25253 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25254 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25255 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0631.g25255 ⟨trivial, trivial, trivial, a25254, trivial⟩

theorem a25256 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25256 ⟨trivial, a25255, trivial⟩

theorem a25257 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0631.g25257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25258 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0631.g25258 ⟨a25257, a25256, a25253, a25252, trivial, trivial, trivial, a25251, trivial⟩

theorem a25259 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0631.g25259 ⟨a25258, trivial, a25249, trivial, trivial⟩

theorem a25260 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25261 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25262 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0631.g25262 ⟨trivial, trivial, trivial⟩

theorem a25263 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0631.g25263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25264 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0631.g25264 ⟨a25263, trivial, trivial, trivial, trivial, a25262, trivial⟩

theorem a25265 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25265 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25266 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0631.g25266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25265, trivial⟩

theorem a25267 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0631.g25267 ⟨a25266, trivial, a25264, trivial⟩

theorem a25268 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25268 ⟨trivial, a25267, trivial⟩

theorem a25269 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25270 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25270 ⟨trivial, trivial, a25269, trivial⟩

theorem a25271 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25272 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0631.g25272 ⟨trivial, trivial, trivial, a25271, trivial⟩

theorem a25273 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25273 ⟨trivial, a25272, trivial⟩

theorem a25274 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25275 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0631.g25275 ⟨a25274, a25273, trivial, trivial, trivial, trivial, trivial, a25270, trivial⟩

theorem a25276 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0631.g25276 ⟨a25275, a25268, trivial, a25261, trivial, trivial⟩

theorem a25277 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25277 ⟨trivial, a25276, trivial⟩

theorem a25278 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25279 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25279 ⟨trivial, trivial, a25278, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
