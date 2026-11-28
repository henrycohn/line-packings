module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0628
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0629
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0630
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0631
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0156

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a25120 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0628.g25120 ⟨trivial, trivial, trivial, trivial⟩

theorem a25121 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0628.g25121 ⟨trivial, trivial, trivial, trivial⟩

theorem a25122 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25122 ⟨trivial, a25121, trivial⟩

theorem a25123 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0628.g25123 ⟨trivial, a25122, a25120, trivial⟩

theorem a25124 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25124 ⟨a25123, a25119, a25084, trivial⟩

theorem a25125 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0628.g25125 ⟨trivial, trivial, trivial, trivial⟩

theorem a25126 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0628.g25126 ⟨trivial, trivial, trivial, trivial⟩

theorem a25127 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0628.g25127 ⟨trivial, a25126, trivial, trivial, trivial⟩

theorem a25128 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0628.g25128 ⟨a25127, trivial, a25125, trivial⟩

theorem a25129 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25130 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0628.g25130 ⟨trivial, trivial, a25129, trivial⟩

theorem a25131 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0628.g25131 ⟨trivial, a25130, trivial, trivial⟩

theorem a25132 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25133 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25134 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0628.g25134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25135 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25135 ⟨trivial, a25134, trivial⟩

theorem a25136 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0628.g25136 ⟨trivial, a25135, trivial, trivial⟩

theorem a25137 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0628.g25137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25138 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0628.g25138 ⟨a25137, a25136, a25133, trivial, trivial, a25132, trivial⟩

theorem a25139 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25139 ⟨a25138, a25131, a25128, trivial⟩

theorem a25140 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25140 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25141 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0628.g25141 ⟨trivial, trivial, trivial⟩

theorem a25142 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25142 ⟨trivial, a25141, trivial⟩

theorem a25143 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0628.g25143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25144 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25144 ⟨a25143, a25142, a25140, trivial⟩

theorem a25145 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0628.g25145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25146 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0628.g25146 ⟨a25145, trivial, trivial, trivial, trivial⟩

theorem a25147 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0628.g25147 ⟨trivial, trivial, trivial⟩

theorem a25148 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0628.g25148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25149 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25149 ⟨a25148, a25147, a25146, trivial⟩

theorem a25150 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25150 ⟨trivial, a25149, trivial⟩

theorem a25151 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0628.g25151 ⟨trivial, trivial, trivial, trivial⟩

theorem a25152 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0628.g25152 ⟨a25151, a25150, a25144, trivial⟩

theorem a25153 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25154 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25155 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0628.g25155 ⟨trivial, a25154, trivial⟩

theorem a25156 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0628.g25156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25157 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0628.g25157 ⟨a25156, a25155, trivial, a25153, trivial⟩

theorem a25158 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25159 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0628.g25159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25160 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0629.g25160 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25161 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25161 ⟨trivial, a25160, trivial⟩

theorem a25162 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0629.g25162 ⟨trivial, a25161, trivial, trivial, trivial⟩

theorem a25163 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25163 ⟨trivial, a25162, trivial⟩

theorem a25164 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0629.g25164 ⟨trivial, a25163, a25159, trivial⟩

theorem a25165 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25165 ⟨trivial, trivial, trivial, trivial⟩

theorem a25166 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0629.g25166 ⟨a25165, trivial⟩

theorem a25167 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0629.g25167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25168 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0629.g25168 ⟨a25167, a25166, a25164, a25158, trivial, trivial, a25157, trivial⟩

theorem a25169 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0629.g25169 ⟨a25168, a25152, a25139, trivial⟩

theorem a25170 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25170 ⟨trivial, trivial, trivial, trivial⟩

theorem a25171 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25171 ⟨trivial, a25170, trivial⟩

theorem a25172 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0629.g25172 ⟨a25171, a25169, trivial⟩

theorem a25173 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25174 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0629.g25174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25175 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0629.g25175 ⟨a25174, a25173, trivial, trivial⟩

theorem a25176 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25177 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block0629.g25177 ⟨trivial, trivial, trivial, a25176, trivial, trivial⟩

theorem a25178 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25178 ⟨trivial, trivial, trivial, trivial⟩

theorem a25179 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25179 ⟨trivial, a25178, trivial⟩

theorem a25180 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0629.g25180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25181 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0629.g25181 ⟨a25180, a25179, a25177, a25175, trivial⟩

theorem a25182 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25182 ⟨trivial, trivial, trivial, trivial⟩

theorem a25183 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0629.g25183 ⟨trivial, trivial, a25182, trivial⟩

theorem a25184 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0629.g25184 ⟨trivial, trivial, trivial, trivial⟩

theorem a25185 : GoodAt (mkPar 10 4) tab10 [2, 4, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25185 ⟨trivial, a25184, trivial⟩

theorem a25186 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0629.g25186 ⟨trivial, a25185, a25183, trivial, trivial⟩

theorem a25187 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25187 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25188 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25188 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25189 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25189 ⟨trivial, a25188, trivial⟩

theorem a25190 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0629.g25190 ⟨trivial, a25189, trivial, a25187, trivial⟩

theorem a25191 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0629.g25191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25192 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25192 ⟨trivial, a25191, trivial⟩

theorem a25193 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0629.g25193 ⟨trivial, a25192, trivial, trivial, trivial⟩

theorem a25194 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0629.g25194 ⟨trivial, trivial, trivial⟩

theorem a25195 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0629.g25195 ⟨trivial, a25194, trivial, trivial, trivial⟩

theorem a25196 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25196 ⟨trivial, a25195, trivial⟩

theorem a25197 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0629.g25197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25198 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0629.g25198 ⟨a25197, a25196, trivial, a25193, trivial⟩

theorem a25199 : GoodAt (mkPar 10 4) tab10 [1, 5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0629.g25199 ⟨trivial, a25198, trivial⟩

theorem a25200 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0630.g25200 ⟨trivial, a25199, a25190, trivial⟩

theorem a25201 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25201 ⟨trivial, trivial, trivial, trivial⟩

theorem a25202 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25203 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0630.g25203 ⟨a25202, trivial, a25201, trivial⟩

theorem a25204 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25205 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25205 ⟨trivial, trivial, trivial, trivial⟩

theorem a25206 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25206 ⟨trivial, a25205, trivial⟩

theorem a25207 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0630.g25207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25208 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0630.g25208 ⟨a25207, a25206, a25204, a25203, trivial⟩

theorem a25209 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25209 ⟨trivial, a25208, trivial⟩

theorem a25210 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25211 : GoodAt (mkPar 10 4) tab10 [0, 1, 6, 7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25212 : GoodAt (mkPar 10 4) tab10 [1, 6, 7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0630.g25212 ⟨a25211, trivial⟩

theorem a25213 : GoodAt (mkPar 10 4) tab10 [6, 7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0630.g25213 ⟨a25212, trivial, trivial⟩

theorem a25214 : GoodAt (mkPar 10 4) tab10 [0, 7, 7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25215 : GoodAt (mkPar 10 4) tab10 [7, 7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0630.g25215 ⟨a25214, trivial⟩

theorem a25216 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0630.g25216 ⟨a25215, a25213, trivial, trivial, trivial, trivial, trivial, a25210, trivial⟩

theorem a25217 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0630.g25217 ⟨a25216, a25209, a25200, a25186, trivial, trivial, trivial, a25181, trivial⟩

theorem a25218 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0630.g25218 ⟨a25217, a25172, a25124, a25074, a25067, trivial⟩

theorem a25219 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25219 ⟨trivial, trivial, trivial, trivial⟩

theorem a25220 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25220 ⟨trivial, trivial, trivial, trivial⟩

theorem a25221 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25221 ⟨trivial, a25220, trivial⟩

theorem a25222 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0630.g25222 ⟨trivial, a25221, trivial, trivial⟩

theorem a25223 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25223 ⟨trivial, trivial, trivial, trivial⟩

theorem a25224 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0630.g25224 ⟨a25223, trivial⟩

theorem a25225 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block0630.g25225 ⟨trivial, a25224, a25222, trivial, a25219, trivial⟩

theorem a25226 : GoodAt (mkPar 10 4) tab10 [1, 4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25226 ⟨trivial, a25225, trivial⟩

theorem a25227 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0630.g25227 ⟨a25226, a25218, trivial⟩

theorem a25228 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0630.g25228 ⟨trivial, trivial, trivial⟩

theorem a25229 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0630.g25229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25230 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0630.g25230 ⟨trivial, trivial, a25229, trivial, trivial⟩

theorem a25231 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0630.g25231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25232 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0630.g25232 ⟨a25231, a25230, a25228, trivial⟩

theorem a25233 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25233 ⟨trivial, trivial, trivial, trivial⟩

theorem a25234 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25234 ⟨trivial, trivial, trivial, trivial⟩

theorem a25235 : GoodAt (mkPar 10 4) tab10 [2, 1, 2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25235 ⟨trivial, a25234, trivial⟩

theorem a25236 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0630.g25236 ⟨trivial, a25235, trivial, a25233, trivial⟩

theorem a25237 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0630.g25237 ⟨trivial, trivial, trivial, trivial⟩

theorem a25238 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0630.g25238 ⟨trivial, a25237, trivial⟩

theorem a25239 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block0630.g25239 ⟨trivial, a25238, trivial, a25236, trivial, trivial⟩

theorem a25240 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25240 ⟨trivial, trivial, trivial, trivial⟩

theorem a25241 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25241 ⟨trivial, trivial, trivial, trivial⟩

theorem a25242 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25242 ⟨trivial, trivial, trivial, trivial⟩

theorem a25243 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0631.g25243 ⟨trivial, a25242, a25241, trivial⟩

theorem a25244 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25244 ⟨trivial, a25243, trivial⟩

theorem a25245 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0631.g25245 ⟨trivial, a25244, trivial, a25240, trivial⟩

theorem a25246 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25246 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25247 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25247 ⟨trivial, trivial, a25246, trivial⟩

theorem a25248 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25249 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0631.g25249 ⟨trivial, trivial, a25248, trivial, trivial⟩

theorem a25250 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0631.g25250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25251 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0631.g25251 ⟨a25250, a25249, a25247, trivial⟩

theorem a25252 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25252 ⟨trivial, a25251, trivial⟩

theorem a25253 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25253 ⟨trivial, trivial, trivial, trivial⟩

theorem a25254 : GoodAt (mkPar 10 4) tab10 [0, 8, 5, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25254 ⟨trivial, trivial, trivial, trivial⟩

theorem a25255 : GoodAt (mkPar 10 4) tab10 [8, 5, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0631.g25255 ⟨a25254, trivial⟩

theorem a25256 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block0631.g25256 ⟨a25255, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a25253, trivial⟩

theorem a25257 : GoodAt (mkPar 10 4) tab10 [0, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0631.g25257 ⟨a25256, a25252, a25245, a25239, trivial, a25232, trivial⟩

theorem a25258 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25259 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25259 ⟨trivial, trivial, a25258, trivial⟩

theorem a25260 : GoodAt (mkPar 10 4) tab10 [5, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0631.g25260 ⟨trivial, trivial, a25259, trivial, trivial⟩

theorem a25261 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25261 ⟨trivial, trivial, trivial, trivial⟩

theorem a25262 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25262 ⟨trivial, a25261, trivial⟩

theorem a25263 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0631.g25263 ⟨trivial, a25262, trivial, trivial, trivial, trivial⟩

theorem a25264 : GoodAt (mkPar 10 4) tab10 [6, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25264 ⟨trivial, trivial, a25263, trivial⟩

theorem a25265 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0631.g25265 ⟨trivial, trivial, trivial⟩

theorem a25266 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25267 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0631.g25267 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25268 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25268 ⟨trivial, trivial, a25267, trivial⟩

theorem a25269 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25269 ⟨trivial, a25268, trivial⟩

theorem a25270 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0631.g25270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25271 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0631.g25271 ⟨a25270, a25269, a25266, a25265, trivial⟩

theorem a25272 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25272 ⟨trivial, trivial, trivial, trivial⟩

theorem a25273 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25273 ⟨trivial, trivial, a25272, trivial⟩

theorem a25274 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25274 ⟨trivial, trivial, trivial, trivial⟩

theorem a25275 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0631.g25275 ⟨trivial, a25274, trivial⟩

theorem a25276 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0631.g25276 ⟨trivial, a25275, a25273, trivial, trivial⟩

theorem a25277 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0631.g25277 ⟨trivial, trivial, trivial, trivial⟩

theorem a25278 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0631.g25278 ⟨trivial, trivial, a25277, trivial⟩

theorem a25279 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 7, 5, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0631.g25279 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
