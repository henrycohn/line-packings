module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1356
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1357
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1358
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1359
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0338

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a54240 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54240 ⟨trivial, a54239, trivial⟩

theorem a54241 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1356.g54241 ⟨trivial, a54240, trivial, trivial, trivial⟩

theorem a54242 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1356.g54242 ⟨a54241, trivial⟩

theorem a54243 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1356.g54243 ⟨trivial, a54242, trivial, trivial⟩

theorem a54244 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1356.g54244 ⟨trivial, a54243, a54238, trivial, trivial, trivial, trivial⟩

theorem a54245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1356.g54245 ⟨a54244, trivial, trivial⟩

theorem a54246 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1356.g54246 ⟨a54245, a54237, trivial⟩

theorem a54247 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1356.g54247 ⟨trivial, trivial, trivial, trivial⟩

theorem a54248 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54248 ⟨trivial, a54247, trivial⟩

theorem a54249 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1356.g54249 ⟨trivial, a54248, trivial, trivial⟩

theorem a54250 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1356.g54250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54251 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 23 Block1356.g54251 ⟨a54250, trivial, a54249, trivial, trivial, trivial, trivial⟩

theorem a54252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1356.g54252 ⟨a54251, trivial, trivial, trivial, trivial⟩

theorem a54253 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1356.g54253 ⟨a54252, a54246, trivial⟩

theorem a54254 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1356.g54254 ⟨trivial, trivial, trivial, trivial⟩

theorem a54255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1356.g54255 ⟨trivial, a54254, trivial, trivial, trivial, trivial⟩

theorem a54256 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1356.g54256 ⟨a54255, trivial, trivial⟩

theorem a54257 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54257 ⟨trivial, a54256, trivial⟩

theorem a54258 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1356.g54258 ⟨trivial, trivial, a54257, trivial⟩

theorem a54259 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1356.g54259 ⟨trivial, trivial, trivial⟩

theorem a54260 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1356.g54260 ⟨trivial, trivial, trivial⟩

theorem a54261 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54261 ⟨trivial, a54260, trivial⟩

theorem a54262 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54262 ⟨trivial, a54261, trivial⟩

theorem a54263 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1356.g54263 ⟨trivial, a54262, a54259, trivial⟩

theorem a54264 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1356.g54264 ⟨trivial, trivial, trivial, trivial⟩

theorem a54265 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54265 ⟨trivial, a54264, trivial⟩

theorem a54266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1356.g54266 ⟨trivial, a54265, trivial, trivial, trivial, trivial, trivial⟩

theorem a54267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1356.g54267 ⟨a54266, trivial, trivial⟩

theorem a54268 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54268 ⟨trivial, a54267, trivial⟩

theorem a54269 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1356.g54269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54270 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1356.g54270 ⟨a54269, a54268, trivial⟩

theorem a54271 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54271 ⟨trivial, a54270, trivial⟩

theorem a54272 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1356.g54272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54273 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1356.g54273 ⟨trivial, trivial, trivial, trivial⟩

theorem a54274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1356.g54274 ⟨trivial, trivial, trivial⟩

theorem a54275 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1356.g54275 ⟨trivial, a54274, a54273, trivial⟩

theorem a54276 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1356.g54276 ⟨trivial, a54275, trivial⟩

theorem a54277 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1356.g54277 ⟨trivial, a54276, trivial, trivial⟩

theorem a54278 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1356.g54278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54279 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 94 Block1356.g54279 ⟨a54278, trivial, a54277, trivial, trivial, trivial, trivial, a54272, trivial⟩

theorem a54280 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1357.g54280 ⟨a54279, a54271, a54263, trivial, trivial, a54258, trivial⟩

theorem a54281 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1357.g54281 ⟨a54280, a54253, trivial⟩

theorem a54282 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1357.g54282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54283 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1357.g54283 ⟨a54282, trivial⟩

theorem a54284 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54284 ⟨trivial, a54283, trivial⟩

theorem a54285 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54285 ⟨trivial, a54284, trivial⟩

theorem a54286 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54286 ⟨trivial, a54285, trivial⟩

theorem a54287 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54287 ⟨trivial, a54286, trivial⟩

theorem a54288 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1357.g54288 ⟨a54287, a54281, trivial⟩

theorem a54289 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1357.g54289 ⟨trivial, trivial, trivial, trivial⟩

theorem a54290 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1357.g54290 ⟨trivial, a54289, trivial, trivial, trivial⟩

theorem a54291 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1357.g54291 ⟨a54290, trivial⟩

theorem a54292 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54292 ⟨trivial, a54291, trivial⟩

theorem a54293 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54293 ⟨trivial, a54292, trivial⟩

theorem a54294 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1357.g54294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54295 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1357.g54295 ⟨a54294, a54293, trivial⟩

theorem a54296 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1357.g54296 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54297 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1357.g54297 ⟨trivial, trivial, trivial⟩

theorem a54298 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1357.g54298 ⟨trivial, a54297, trivial, trivial⟩

theorem a54299 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1357.g54299 ⟨trivial, trivial, a54298, trivial⟩

theorem a54300 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1357.g54300 ⟨trivial, trivial, trivial, trivial⟩

theorem a54301 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1357.g54301 ⟨trivial, a54300, trivial, trivial, trivial⟩

theorem a54302 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1357.g54302 ⟨a54301, trivial⟩

theorem a54303 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54303 ⟨trivial, a54302, trivial⟩

theorem a54304 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54304 ⟨trivial, a54303, trivial⟩

theorem a54305 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1357.g54305 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54306 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1357.g54306 ⟨a54305, trivial⟩

theorem a54307 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54307 ⟨trivial, a54306, trivial⟩

theorem a54308 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1357.g54308 ⟨trivial, trivial, a54307, trivial⟩

theorem a54309 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1357.g54309 ⟨trivial, a54308, trivial, trivial, trivial, trivial⟩

theorem a54310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1357.g54310 ⟨a54309, trivial, trivial⟩

theorem a54311 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54311 ⟨trivial, a54310, trivial⟩

theorem a54312 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54312 ⟨trivial, a54311, trivial⟩

theorem a54313 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54313 ⟨trivial, a54312, trivial⟩

theorem a54314 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1357.g54314 ⟨trivial, trivial, trivial, trivial⟩

theorem a54315 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54315 ⟨trivial, a54314, trivial⟩

theorem a54316 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1357.g54316 ⟨trivial, a54315, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54317 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1357.g54317 ⟨a54316, a54313, a54304, trivial⟩

theorem a54318 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1357.g54318 ⟨trivial, a54317, trivial⟩

theorem a54319 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1357.g54319 ⟨trivial, trivial, trivial, trivial⟩

theorem a54320 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1358.g54320 ⟨trivial, a54319, trivial⟩

theorem a54321 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1358.g54321 ⟨trivial, a54320, trivial, trivial, trivial⟩

theorem a54322 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1358.g54322 ⟨trivial, a54321, trivial⟩

theorem a54323 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1358.g54323 ⟨trivial, a54322, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54324 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1358.g54324 ⟨a54323, a54318, a54299, a54296, trivial, trivial, a54295, trivial⟩

theorem a54325 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1358.g54325 ⟨a54324, a54288, a54208, a54193, trivial⟩

theorem a54326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1358.g54326 ⟨trivial, trivial, trivial⟩

theorem a54327 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1358.g54327 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54328 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1358.g54328 ⟨a54327, trivial, trivial⟩

theorem a54329 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1358.g54329 ⟨trivial, trivial, a54328, trivial⟩

theorem a54330 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1358.g54330 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54331 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1358.g54331 ⟨a54330, trivial, trivial⟩

theorem a54332 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1358.g54332 ⟨trivial, a54331, trivial⟩

theorem a54333 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1358.g54333 ⟨trivial, a54332, a54329, a54326, trivial⟩

theorem a54334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1358.g54334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54335 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1358.g54335 ⟨a54334, trivial, trivial⟩

theorem a54336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1358.g54336 ⟨trivial, trivial, trivial⟩

theorem a54337 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1358.g54337 ⟨a54336, trivial⟩

theorem a54338 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1358.g54338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54339 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1358.g54339 ⟨a54338, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54340 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1358.g54340 ⟨a54339, a54337, a54335, trivial⟩

theorem a54341 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1358.g54341 ⟨trivial, trivial, trivial, trivial⟩

theorem a54342 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1358.g54342 ⟨a54341, trivial, a54340, trivial⟩

theorem a54343 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1358.g54343 ⟨trivial, trivial, trivial⟩

theorem a54344 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1358.g54344 ⟨a54343, trivial⟩

theorem a54345 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1358.g54345 ⟨trivial, a54344, trivial, trivial, trivial⟩

theorem a54346 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1358.g54346 ⟨a54345, trivial⟩

theorem a54347 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1358.g54347 ⟨a54346, trivial⟩

theorem a54348 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1358.g54348 ⟨trivial, trivial, trivial, trivial⟩

theorem a54349 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1358.g54349 ⟨trivial, a54348, trivial⟩

theorem a54350 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1358.g54350 ⟨trivial, a54349, trivial, trivial⟩

theorem a54351 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1358.g54351 ⟨a54350, trivial⟩

theorem a54352 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1358.g54352 ⟨trivial, a54351, trivial, trivial⟩

theorem a54353 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 27 Block1358.g54353 ⟨trivial, trivial, a54352, trivial, trivial, trivial⟩

theorem a54354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1358.g54354 ⟨a54353, trivial, trivial⟩

theorem a54355 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1358.g54355 ⟨a54354, a54347, trivial⟩

theorem a54356 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1358.g54356 ⟨trivial, trivial, trivial, trivial⟩

theorem a54357 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1358.g54357 ⟨trivial, a54356, trivial⟩

theorem a54358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1358.g54358 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54359 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1358.g54359 ⟨a54358, a54357, trivial⟩

theorem a54360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54360 ⟨trivial, a54359, trivial⟩

theorem a54361 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1359.g54361 ⟨trivial, trivial, trivial⟩

theorem a54362 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1359.g54362 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54363 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1359.g54363 ⟨a54362, a54361, trivial⟩

theorem a54364 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54364 ⟨trivial, a54363, trivial⟩

theorem a54365 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1359.g54365 ⟨trivial, a54364, trivial, trivial⟩

theorem a54366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1359.g54366 ⟨trivial, trivial, trivial⟩

theorem a54367 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54367 ⟨trivial, a54366, trivial⟩

theorem a54368 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54368 ⟨trivial, a54367, trivial⟩

theorem a54369 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54369 ⟨trivial, a54368, trivial⟩

theorem a54370 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1359.g54370 ⟨trivial, trivial, trivial, trivial⟩

theorem a54371 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54371 ⟨trivial, a54370, trivial⟩

theorem a54372 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1359.g54372 ⟨trivial, a54371, trivial, trivial⟩

theorem a54373 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1359.g54373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54374 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 47 Block1359.g54374 ⟨a54373, trivial, a54372, trivial, trivial, trivial, trivial, trivial⟩

theorem a54375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1359.g54375 ⟨a54374, a54369, a54365, trivial, trivial, a54360, trivial⟩

theorem a54376 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1359.g54376 ⟨a54375, a54355, trivial⟩

theorem a54377 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1359.g54377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1359.g54378 ⟨a54377, trivial, trivial⟩

theorem a54379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1359.g54379 ⟨a54378, trivial, trivial⟩

theorem a54380 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54380 ⟨trivial, a54379, trivial⟩

theorem a54381 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1359.g54381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54382 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1359.g54382 ⟨a54381, trivial, trivial, trivial, trivial, trivial⟩

theorem a54383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1359.g54383 ⟨a54382, a54380, trivial⟩

theorem a54384 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1359.g54384 ⟨trivial, trivial, trivial, trivial⟩

theorem a54385 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1359.g54385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54386 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1359.g54386 ⟨a54385, trivial, a54384, trivial⟩

theorem a54387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1359.g54387 ⟨a54386, trivial⟩

theorem a54388 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54388 ⟨trivial, a54387, trivial⟩

theorem a54389 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1359.g54389 ⟨trivial, trivial, trivial, trivial⟩

theorem a54390 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1359.g54390 ⟨a54389, trivial⟩

theorem a54391 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1359.g54391 ⟨trivial, a54390, trivial, trivial, trivial⟩

theorem a54392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1359.g54392 ⟨a54391, a54388, trivial, trivial⟩

theorem a54393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1359.g54393 ⟨a54392, trivial⟩

theorem a54394 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1359.g54394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1359.g54395 ⟨a54394, trivial, trivial⟩

theorem a54396 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1359.g54396 ⟨a54395, a54393, trivial⟩

theorem a54397 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1359.g54397 ⟨trivial, a54396, trivial⟩

theorem a54398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1359.g54398 ⟨trivial, trivial, trivial, trivial⟩

theorem a54399 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1359.g54399 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
