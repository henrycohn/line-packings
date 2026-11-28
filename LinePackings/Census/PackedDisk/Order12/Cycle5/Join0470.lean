module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1880
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1881
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1882
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1883
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0469

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a75200 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75200 ⟨trivial, a75199, trivial⟩

theorem a75201 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1880.g75201 ⟨trivial, a75200, trivial, a75198, trivial⟩

theorem a75202 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1880.g75202 ⟨a75201, a75197, a75164, a75162, trivial⟩

theorem a75203 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1880.g75203 ⟨trivial, trivial, trivial⟩

theorem a75204 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1880.g75204 ⟨a75203, trivial⟩

theorem a75205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1880.g75205 ⟨trivial, trivial, trivial⟩

theorem a75206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1880.g75206 ⟨a75205, trivial⟩

theorem a75207 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1880.g75207 ⟨trivial, a75206, a75204, trivial⟩

theorem a75208 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1880.g75208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75209 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1880.g75209 ⟨trivial, trivial, trivial, trivial, a75208, trivial⟩

theorem a75210 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75210 ⟨trivial, a75209, trivial⟩

theorem a75211 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1880.g75211 ⟨trivial, a75210, trivial, trivial, trivial, trivial⟩

theorem a75212 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1880.g75212 ⟨trivial, trivial, a75211, trivial⟩

theorem a75213 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1880.g75213 ⟨a75212, trivial⟩

theorem a75214 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1880.g75214 ⟨trivial, a75213, trivial, trivial, trivial⟩

theorem a75215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1880.g75215 ⟨a75214, a75207, trivial⟩

theorem a75216 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1880.g75216 ⟨a75215, trivial⟩

theorem a75217 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1880.g75217 ⟨trivial, trivial, trivial, trivial⟩

theorem a75218 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75218 ⟨trivial, a75217, trivial⟩

theorem a75219 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1880.g75219 ⟨trivial, a75218, trivial, trivial, trivial, trivial⟩

theorem a75220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1880.g75220 ⟨a75219, trivial, trivial⟩

theorem a75221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1880.g75221 ⟨a75220, a75216, trivial⟩

theorem a75222 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1880.g75222 ⟨trivial, trivial, trivial⟩

theorem a75223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75223 ⟨trivial, a75222, trivial⟩

theorem a75224 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1880.g75224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75225 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1880.g75225 ⟨a75224, trivial, trivial⟩

theorem a75226 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1880.g75226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75227 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1880.g75227 ⟨a75226, a75225, trivial⟩

theorem a75228 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75228 ⟨trivial, a75227, trivial⟩

theorem a75229 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1880.g75229 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75230 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1880.g75230 ⟨trivial, trivial, trivial, trivial⟩

theorem a75231 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1880.g75231 ⟨trivial, trivial, a75230, trivial⟩

theorem a75232 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75232 ⟨trivial, a75231, trivial⟩

theorem a75233 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1880.g75233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75234 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 23 Block1880.g75234 ⟨a75233, a75232, trivial, a75229, trivial, trivial, trivial, trivial⟩

theorem a75235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1880.g75235 ⟨a75234, a75228, trivial, trivial, a75223, trivial⟩

theorem a75236 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1880.g75236 ⟨a75235, a75221, trivial⟩

theorem a75237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1880.g75237 ⟨trivial, trivial, trivial⟩

theorem a75238 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75238 ⟨trivial, a75237, trivial⟩

theorem a75239 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1880.g75239 ⟨trivial, a75238, trivial⟩

theorem a75240 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75240 ⟨trivial, a75239, trivial⟩

theorem a75241 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1881.g75241 ⟨a75240, trivial⟩

theorem a75242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1881.g75242 ⟨a75241, trivial, trivial⟩

theorem a75243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75243 ⟨trivial, a75242, trivial⟩

theorem a75244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75244 ⟨trivial, a75243, trivial⟩

theorem a75245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1881.g75245 ⟨trivial, trivial, trivial, trivial⟩

theorem a75246 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1881.g75246 ⟨a75245, trivial⟩

theorem a75247 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1881.g75247 ⟨trivial, a75246, trivial, trivial⟩

theorem a75248 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75248 ⟨trivial, a75247, trivial⟩

theorem a75249 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1881.g75249 ⟨trivial, trivial, trivial, trivial⟩

theorem a75250 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1881.g75250 ⟨trivial, trivial, trivial, trivial⟩

theorem a75251 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75251 ⟨trivial, a75250, trivial⟩

theorem a75252 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1881.g75252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75253 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1881.g75253 ⟨a75252, a75251, trivial, trivial, trivial, a75249, trivial⟩

theorem a75254 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1881.g75254 ⟨a75253, a75248, trivial, trivial⟩

theorem a75255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1881.g75255 ⟨a75254, a75244, trivial⟩

theorem a75256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1881.g75256 ⟨trivial, trivial, trivial⟩

theorem a75257 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1881.g75257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75258 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1881.g75258 ⟨a75257, trivial, trivial, a75256, trivial⟩

theorem a75259 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1881.g75259 ⟨a75258, a75255, trivial⟩

theorem a75260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1881.g75260 ⟨trivial, trivial, trivial, trivial⟩

theorem a75261 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1881.g75261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75262 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1881.g75262 ⟨a75261, a75260, trivial⟩

theorem a75263 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1881.g75263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1881.g75264 ⟨a75263, trivial, a75262, trivial⟩

theorem a75265 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1881.g75265 ⟨trivial, trivial, trivial⟩

theorem a75266 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75266 ⟨trivial, a75265, trivial⟩

theorem a75267 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75267 ⟨trivial, a75266, trivial⟩

theorem a75268 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1881.g75268 ⟨trivial, trivial, trivial, trivial⟩

theorem a75269 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1881.g75269 ⟨trivial, trivial, trivial, a75268, trivial⟩

theorem a75270 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1881.g75270 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75271 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1881.g75271 ⟨trivial, trivial, trivial, trivial⟩

theorem a75272 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1881.g75272 ⟨trivial, trivial, a75271, trivial⟩

theorem a75273 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75273 ⟨trivial, a75272, trivial⟩

theorem a75274 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1881.g75274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75275 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1881.g75275 ⟨a75274, a75273, trivial, a75270, trivial, trivial, trivial, a75269, trivial⟩

theorem a75276 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1881.g75276 ⟨a75275, a75267, trivial, trivial, a75264, trivial⟩

theorem a75277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1881.g75277 ⟨a75276, a75259, trivial⟩

theorem a75278 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1881.g75278 ⟨trivial, trivial, trivial⟩

theorem a75279 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1881.g75279 ⟨trivial, a75278, trivial⟩

theorem a75280 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1882.g75280 ⟨a75279, a75277, trivial⟩

theorem a75281 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75281 ⟨trivial, trivial, trivial, trivial⟩

theorem a75282 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1882.g75282 ⟨trivial, a75281, trivial, trivial⟩

theorem a75283 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1882.g75283 ⟨a75282, trivial, trivial⟩

theorem a75284 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75284 ⟨trivial, a75283, trivial⟩

theorem a75285 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1882.g75285 ⟨trivial, trivial, trivial⟩

theorem a75286 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75286 ⟨trivial, a75285, trivial⟩

theorem a75287 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1882.g75287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75288 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1882.g75288 ⟨a75287, a75286, a75284, trivial⟩

theorem a75289 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75289 ⟨trivial, trivial, trivial, trivial⟩

theorem a75290 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block1882.g75290 ⟨trivial, trivial, trivial, a75289, trivial, trivial⟩

theorem a75291 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1882.g75291 ⟨trivial, trivial, trivial⟩

theorem a75292 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1882.g75292 ⟨trivial, trivial, a75291, trivial⟩

theorem a75293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1882.g75293 ⟨trivial, trivial, trivial⟩

theorem a75294 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75294 ⟨trivial, a75293, trivial⟩

theorem a75295 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75295 ⟨trivial, trivial, trivial, trivial⟩

theorem a75296 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75296 ⟨trivial, a75295, trivial⟩

theorem a75297 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1882.g75297 ⟨trivial, a75296, trivial, trivial, trivial⟩

theorem a75298 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1882.g75298 ⟨a75297, a75294, trivial⟩

theorem a75299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1882.g75299 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75300 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1882.g75300 ⟨a75299, a75298, trivial⟩

theorem a75301 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1882.g75301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75302 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1882.g75302 ⟨a75301, trivial, trivial⟩

theorem a75303 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1882.g75303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1882.g75304 ⟨a75303, a75302, trivial⟩

theorem a75305 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75305 ⟨trivial, a75304, trivial⟩

theorem a75306 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75306 ⟨trivial, trivial, trivial, trivial⟩

theorem a75307 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75307 ⟨trivial, trivial, trivial, trivial⟩

theorem a75308 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75308 ⟨trivial, a75307, trivial⟩

theorem a75309 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1882.g75309 ⟨trivial, a75308, trivial, trivial⟩

theorem a75310 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1882.g75310 ⟨trivial, trivial, a75309, trivial⟩

theorem a75311 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75311 ⟨trivial, a75310, trivial⟩

theorem a75312 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1882.g75312 ⟨trivial, a75311, trivial, trivial, trivial, a75306, trivial⟩

theorem a75313 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1882.g75313 ⟨a75312, a75305, a75300, trivial⟩

theorem a75314 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1882.g75314 ⟨trivial, a75313, trivial⟩

theorem a75315 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75315 ⟨trivial, trivial, trivial, trivial⟩

theorem a75316 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1882.g75316 ⟨trivial, trivial, trivial, a75315, trivial⟩

theorem a75317 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1882.g75317 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75318 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75318 ⟨trivial, trivial, trivial, trivial⟩

theorem a75319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1882.g75319 ⟨trivial, trivial, trivial, trivial⟩

theorem a75320 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75320 ⟨trivial, a75319, trivial⟩

theorem a75321 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1883.g75321 ⟨trivial, a75320, trivial, a75318, trivial⟩

theorem a75322 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75322 ⟨trivial, a75321, trivial⟩

theorem a75323 : GoodAt (mkPar 12 5) tab12 [9, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1883.g75323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75324 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block1883.g75324 ⟨a75323, a75322, trivial, trivial, a75317, trivial, trivial, trivial, trivial, a75316, trivial⟩

theorem a75325 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1883.g75325 ⟨a75324, a75314, a75292, a75290, trivial, trivial, a75288, trivial⟩

theorem a75326 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1883.g75326 ⟨a75325, a75280, a75236, trivial⟩

theorem a75327 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1883.g75327 ⟨trivial, trivial, trivial⟩

theorem a75328 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75328 ⟨trivial, a75327, trivial⟩

theorem a75329 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1883.g75329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75330 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1883.g75330 ⟨a75329, a75328, trivial, trivial⟩

theorem a75331 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75331 ⟨trivial, a75330, trivial⟩

theorem a75332 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1883.g75332 ⟨a75331, a75326, trivial⟩

theorem a75333 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1883.g75333 ⟨trivial, trivial, trivial⟩

theorem a75334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1883.g75334 ⟨a75333, trivial⟩

theorem a75335 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75335 ⟨trivial, a75334, trivial⟩

theorem a75336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1883.g75336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75337 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1883.g75337 ⟨trivial, trivial, trivial, a75336, trivial⟩

theorem a75338 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1883.g75338 ⟨a75337, trivial⟩

theorem a75339 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75339 ⟨trivial, a75338, trivial⟩

theorem a75340 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1883.g75340 ⟨trivial, a75339, trivial, trivial, trivial, trivial⟩

theorem a75341 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1883.g75341 ⟨a75340, trivial, trivial, trivial⟩

theorem a75342 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1883.g75342 ⟨trivial, trivial, a75341, trivial⟩

theorem a75343 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75343 ⟨trivial, a75342, trivial⟩

theorem a75344 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75344 ⟨trivial, a75343, trivial⟩

theorem a75345 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75345 ⟨trivial, a75344, trivial⟩

theorem a75346 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1883.g75346 ⟨trivial, trivial, trivial⟩

theorem a75347 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1883.g75347 ⟨trivial, a75346, trivial, trivial, trivial, trivial, trivial⟩

theorem a75348 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1883.g75348 ⟨a75347, a75345, a75335, trivial⟩

theorem a75349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1883.g75349 ⟨trivial, trivial, trivial⟩

theorem a75350 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1883.g75350 ⟨trivial, trivial, a75349, trivial⟩

theorem a75351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1883.g75351 ⟨trivial, trivial, trivial, trivial⟩

theorem a75352 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75352 ⟨trivial, a75351, trivial⟩

theorem a75353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75353 ⟨trivial, a75352, trivial⟩

theorem a75354 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75354 ⟨trivial, a75353, trivial⟩

theorem a75355 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1883.g75355 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75356 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1883.g75356 ⟨a75355, a75354, trivial⟩

theorem a75357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1883.g75357 ⟨trivial, trivial, trivial⟩

theorem a75358 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1883.g75358 ⟨trivial, a75357, trivial⟩

theorem a75359 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1883.g75359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
