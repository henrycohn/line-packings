module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1208
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1209
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1210
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1211
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0301

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1208.g48320 ⟨a48319, trivial, trivial, trivial, trivial, trivial⟩

theorem a48321 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1208.g48321 ⟨a48320, trivial, trivial⟩

theorem a48322 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48322 ⟨trivial, trivial, trivial, trivial⟩

theorem a48323 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1208.g48323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48324 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1208.g48324 ⟨a48323, trivial, trivial, trivial, a48322, trivial⟩

theorem a48325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1208.g48325 ⟨a48324, a48321, trivial⟩

theorem a48326 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48326 ⟨trivial, a48325, trivial⟩

theorem a48327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48327 ⟨trivial, trivial, trivial, trivial⟩

theorem a48328 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48328 ⟨trivial, trivial, trivial, trivial⟩

theorem a48329 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48329 ⟨trivial, a48328, trivial⟩

theorem a48330 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1208.g48330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48331 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1208.g48331 ⟨a48330, a48329, trivial, trivial, trivial, trivial, a48327, trivial⟩

theorem a48332 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1208.g48332 ⟨a48331, a48326, a48318, trivial⟩

theorem a48333 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1208.g48333 ⟨trivial, trivial, trivial⟩

theorem a48334 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48334 ⟨trivial, a48333, trivial⟩

theorem a48335 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1208.g48335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48336 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1208.g48336 ⟨a48335, a48334, trivial, trivial, trivial⟩

theorem a48337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1208.g48337 ⟨a48336, trivial, trivial⟩

theorem a48338 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48338 ⟨trivial, trivial, trivial, trivial⟩

theorem a48339 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48339 ⟨trivial, a48338, trivial⟩

theorem a48340 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1208.g48340 ⟨trivial, a48339, trivial, trivial, trivial⟩

theorem a48341 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1208.g48341 ⟨a48340, a48337, trivial⟩

theorem a48342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1208.g48342 ⟨trivial, trivial, trivial⟩

theorem a48343 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1208.g48343 ⟨trivial, trivial, trivial⟩

theorem a48344 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48344 ⟨trivial, a48343, trivial⟩

theorem a48345 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1208.g48345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48346 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1208.g48346 ⟨a48345, a48344, trivial, trivial, trivial, a48342, trivial⟩

theorem a48347 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1208.g48347 ⟨a48346, trivial, trivial⟩

theorem a48348 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1208.g48348 ⟨trivial, trivial, trivial⟩

theorem a48349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1208.g48349 ⟨trivial, a48348, trivial, trivial⟩

theorem a48350 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48350 ⟨trivial, trivial, trivial, trivial⟩

theorem a48351 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48351 ⟨trivial, a48350, trivial⟩

theorem a48352 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1208.g48352 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48353 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1208.g48353 ⟨a48352, a48351, trivial, trivial, a48349, trivial⟩

theorem a48354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1208.g48354 ⟨a48353, a48347, trivial⟩

theorem a48355 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48355 ⟨trivial, a48354, trivial⟩

theorem a48356 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48356 ⟨trivial, trivial, trivial, trivial⟩

theorem a48357 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48357 ⟨trivial, trivial, trivial, trivial⟩

theorem a48358 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1208.g48358 ⟨trivial, trivial, trivial, trivial⟩

theorem a48359 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1208.g48359 ⟨trivial, a48358, trivial⟩

theorem a48360 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1209.g48360 ⟨trivial, a48359, a48357, trivial⟩

theorem a48361 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48361 ⟨trivial, a48360, trivial⟩

theorem a48362 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1209.g48362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48363 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48363 ⟨trivial, a48362, trivial⟩

theorem a48364 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1209.g48364 ⟨trivial, a48363, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48365 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1209.g48365 ⟨a48364, a48361, trivial, trivial, trivial, a48356, trivial⟩

theorem a48366 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1209.g48366 ⟨a48365, a48355, a48341, trivial⟩

theorem a48367 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1209.g48367 ⟨trivial, trivial, trivial, trivial⟩

theorem a48368 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48368 ⟨trivial, a48367, trivial⟩

theorem a48369 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1209.g48369 ⟨a48368, a48366, trivial⟩

theorem a48370 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1209.g48370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48371 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1209.g48371 ⟨a48370, trivial, trivial⟩

theorem a48372 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1209.g48372 ⟨trivial, trivial, a48371, trivial⟩

theorem a48373 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48373 ⟨trivial, a48372, trivial⟩

theorem a48374 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1209.g48374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48375 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1209.g48375 ⟨a48374, a48373, trivial, trivial, trivial⟩

theorem a48376 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1209.g48376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48377 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1209.g48377 ⟨a48376, trivial, trivial⟩

theorem a48378 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1209.g48378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1209.g48379 ⟨a48378, trivial, a48377, trivial⟩

theorem a48380 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48380 ⟨trivial, a48379, trivial⟩

theorem a48381 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1209.g48381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48382 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1209.g48382 ⟨a48381, a48380, trivial, trivial, trivial⟩

theorem a48383 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48383 ⟨trivial, a48382, trivial⟩

theorem a48384 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1209.g48384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48385 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48385 ⟨trivial, a48384, trivial⟩

theorem a48386 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1209.g48386 ⟨trivial, a48385, trivial, trivial, trivial, trivial⟩

theorem a48387 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48387 ⟨trivial, a48386, trivial⟩

theorem a48388 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1209.g48388 ⟨trivial, a48387, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48389 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1209.g48389 ⟨a48388, a48383, trivial, trivial, trivial, trivial, a48375, trivial⟩

theorem a48390 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1209.g48390 ⟨a48389, a48369, trivial, trivial, a48332, trivial⟩

theorem a48391 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1209.g48391 ⟨a48390, a48313, trivial⟩

theorem a48392 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1209.g48392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48393 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1209.g48393 ⟨a48392, trivial, trivial⟩

theorem a48394 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1209.g48394 ⟨trivial, trivial, trivial, trivial⟩

theorem a48395 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48395 ⟨trivial, a48394, trivial⟩

theorem a48396 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1209.g48396 ⟨trivial, a48395, trivial, trivial, trivial, trivial⟩

theorem a48397 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1209.g48397 ⟨a48396, a48393, trivial⟩

theorem a48398 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1209.g48398 ⟨trivial, a48397, trivial⟩

theorem a48399 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1209.g48399 ⟨a48398, a48391, trivial⟩

theorem a48400 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1210.g48400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48401 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48401 ⟨trivial, a48400, trivial⟩

theorem a48402 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1210.g48402 ⟨trivial, a48401, trivial, trivial, trivial⟩

theorem a48403 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1210.g48403 ⟨trivial, trivial, a48402, trivial⟩

theorem a48404 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1210.g48404 ⟨a48403, trivial⟩

theorem a48405 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1210.g48405 ⟨trivial, a48404, trivial, trivial, trivial, trivial⟩

theorem a48406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1210.g48406 ⟨a48405, trivial, trivial⟩

theorem a48407 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1210.g48407 ⟨a48406, trivial⟩

theorem a48408 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1210.g48408 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1210.g48409 ⟨a48408, trivial, trivial⟩

theorem a48410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1210.g48410 ⟨a48409, a48407, trivial⟩

theorem a48411 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1210.g48411 ⟨trivial, trivial, trivial⟩

theorem a48412 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1210.g48412 ⟨trivial, trivial, trivial⟩

theorem a48413 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48413 ⟨trivial, a48412, trivial⟩

theorem a48414 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1210.g48414 ⟨trivial, trivial, trivial, trivial⟩

theorem a48415 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48415 ⟨trivial, a48414, trivial⟩

theorem a48416 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1210.g48416 ⟨trivial, a48415, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48417 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1210.g48417 ⟨a48416, a48413, trivial, trivial, a48411, trivial⟩

theorem a48418 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1210.g48418 ⟨a48417, a48410, trivial⟩

theorem a48419 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1210.g48419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48420 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1210.g48420 ⟨a48419, trivial⟩

theorem a48421 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48421 ⟨trivial, a48420, trivial⟩

theorem a48422 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1210.g48422 ⟨trivial, trivial, trivial, trivial⟩

theorem a48423 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48423 ⟨trivial, a48422, trivial⟩

theorem a48424 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1210.g48424 ⟨trivial, a48423, a48421, trivial, trivial, trivial, trivial, trivial⟩

theorem a48425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1210.g48425 ⟨a48424, trivial, trivial, trivial⟩

theorem a48426 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1210.g48426 ⟨a48425, trivial, trivial⟩

theorem a48427 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48427 ⟨trivial, a48426, trivial⟩

theorem a48428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1210.g48428 ⟨trivial, trivial, trivial, trivial⟩

theorem a48429 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1210.g48429 ⟨trivial, trivial, trivial⟩

theorem a48430 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48430 ⟨trivial, a48429, trivial⟩

theorem a48431 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1210.g48431 ⟨trivial, trivial, trivial, trivial⟩

theorem a48432 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48432 ⟨trivial, a48431, trivial⟩

theorem a48433 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1210.g48433 ⟨trivial, a48432, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48434 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1210.g48434 ⟨a48433, a48430, trivial, trivial, a48428, trivial⟩

theorem a48435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1210.g48435 ⟨a48434, a48427, trivial⟩

theorem a48436 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48436 ⟨trivial, a48435, trivial⟩

theorem a48437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1210.g48437 ⟨trivial, trivial, trivial⟩

theorem a48438 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1210.g48438 ⟨trivial, a48437, trivial⟩

theorem a48439 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1210.g48439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1211.g48440 ⟨a48439, a48438, trivial, trivial⟩

theorem a48441 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1211.g48441 ⟨trivial, trivial, trivial⟩

theorem a48442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1211.g48442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48443 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1211.g48443 ⟨a48442, trivial, trivial⟩

theorem a48444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48444 ⟨trivial, a48443, trivial⟩

theorem a48445 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48445 ⟨trivial, a48444, trivial⟩

theorem a48446 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1211.g48446 ⟨trivial, trivial, trivial, trivial⟩

theorem a48447 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48447 ⟨trivial, a48446, trivial⟩

theorem a48448 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1211.g48448 ⟨trivial, a48447, trivial, trivial, trivial, trivial, trivial⟩

theorem a48449 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1211.g48449 ⟨a48448, a48445, a48441, trivial⟩

theorem a48450 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48450 ⟨trivial, a48449, trivial⟩

theorem a48451 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1211.g48451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48452 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48452 ⟨trivial, a48451, trivial⟩

theorem a48453 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1211.g48453 ⟨trivial, a48452, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48454 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1211.g48454 ⟨a48453, a48450, trivial, trivial, trivial, a48440, trivial⟩

theorem a48455 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1211.g48455 ⟨a48454, a48436, a48418, trivial⟩

theorem a48456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1211.g48456 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48457 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1211.g48457 ⟨a48456, trivial, trivial⟩

theorem a48458 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1211.g48458 ⟨trivial, trivial, trivial⟩

theorem a48459 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1211.g48459 ⟨trivial, a48458, trivial, trivial, trivial, trivial⟩

theorem a48460 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1211.g48460 ⟨a48459, a48457, trivial⟩

theorem a48461 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1211.g48461 ⟨trivial, trivial, a48460, trivial⟩

theorem a48462 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1211.g48462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48463 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1211.g48463 ⟨trivial, trivial, a48462, trivial⟩

theorem a48464 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1211.g48464 ⟨a48463, trivial⟩

theorem a48465 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1211.g48465 ⟨trivial, a48464, trivial, trivial, trivial, trivial⟩

theorem a48466 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1211.g48466 ⟨a48465, trivial, trivial, trivial⟩

theorem a48467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1211.g48467 ⟨a48466, trivial⟩

theorem a48468 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1211.g48468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48469 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1211.g48469 ⟨a48468, trivial, trivial⟩

theorem a48470 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48470 ⟨trivial, a48469, trivial⟩

theorem a48471 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1211.g48471 ⟨trivial, trivial, trivial, trivial⟩

theorem a48472 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1211.g48472 ⟨trivial, a48471, trivial⟩

theorem a48473 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1211.g48473 ⟨trivial, a48472, trivial, trivial, trivial, trivial, trivial⟩

theorem a48474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1211.g48474 ⟨a48473, a48470, trivial, trivial⟩

theorem a48475 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1211.g48475 ⟨a48474, a48467, trivial⟩

theorem a48476 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1211.g48476 ⟨trivial, trivial, trivial, trivial⟩

theorem a48477 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1211.g48477 ⟨trivial, trivial, a48476, trivial⟩

theorem a48478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1211.g48478 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48479 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1211.g48479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
