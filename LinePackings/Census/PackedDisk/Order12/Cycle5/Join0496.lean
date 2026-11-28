module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1984
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1985
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1986
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1987
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0495

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a79360 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1984.g79360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1984.g79361 ⟨a79360, a79359, trivial⟩

theorem a79362 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79362 ⟨trivial, a79361, trivial⟩

theorem a79363 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1984.g79363 ⟨trivial, trivial, trivial⟩

theorem a79364 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1984.g79364 ⟨trivial, trivial, trivial, trivial⟩

theorem a79365 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79365 ⟨trivial, a79364, trivial⟩

theorem a79366 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1984.g79366 ⟨trivial, a79365, trivial, trivial, trivial, trivial, a79363, trivial⟩

theorem a79367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1984.g79367 ⟨a79366, a79362, trivial, trivial⟩

theorem a79368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1984.g79368 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79369 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1984.g79369 ⟨trivial, trivial, trivial, trivial, a79368, trivial⟩

theorem a79370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1984.g79370 ⟨a79369, a79367, trivial⟩

theorem a79371 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1984.g79371 ⟨trivial, trivial, trivial, trivial⟩

theorem a79372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1984.g79372 ⟨trivial, trivial, trivial⟩

theorem a79373 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79373 ⟨trivial, a79372, trivial⟩

theorem a79374 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1984.g79374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79375 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1984.g79375 ⟨a79374, a79373, trivial, trivial⟩

theorem a79376 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1984.g79376 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79377 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1984.g79377 ⟨a79376, a79375, trivial⟩

theorem a79378 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79378 ⟨trivial, a79377, trivial⟩

theorem a79379 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1984.g79379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79380 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1984.g79380 ⟨trivial, trivial, a79379, trivial⟩

theorem a79381 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1984.g79381 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79382 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1984.g79382 ⟨trivial, trivial, a79381, trivial⟩

theorem a79383 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79383 ⟨trivial, a79382, trivial⟩

theorem a79384 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1984.g79384 ⟨trivial, a79383, trivial, trivial, trivial, trivial, trivial, a79380, trivial⟩

theorem a79385 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1984.g79385 ⟨a79384, a79378, a79371, trivial, trivial, a79370, trivial⟩

theorem a79386 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1984.g79386 ⟨a79385, trivial, trivial⟩

theorem a79387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1984.g79387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79388 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1984.g79388 ⟨a79387, trivial, trivial⟩

theorem a79389 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1984.g79389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79390 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1984.g79390 ⟨a79389, a79388, trivial⟩

theorem a79391 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79391 ⟨trivial, a79390, trivial⟩

theorem a79392 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1984.g79392 ⟨trivial, trivial, trivial, trivial⟩

theorem a79393 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79393 ⟨trivial, a79392, trivial⟩

theorem a79394 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1984.g79394 ⟨trivial, a79393, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79395 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1984.g79395 ⟨a79394, a79391, trivial, trivial⟩

theorem a79396 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1984.g79396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79397 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1984.g79397 ⟨a79396, trivial, trivial⟩

theorem a79398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79398 ⟨trivial, a79397, trivial⟩

theorem a79399 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1984.g79399 ⟨trivial, a79398, trivial⟩

theorem a79400 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1985.g79400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79401 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1985.g79401 ⟨a79400, a79399, trivial, trivial⟩

theorem a79402 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79402 ⟨trivial, a79401, trivial⟩

theorem a79403 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1985.g79403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79404 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1985.g79404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79405 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79405 ⟨trivial, a79404, trivial⟩

theorem a79406 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1985.g79406 ⟨trivial, a79405, trivial, trivial, trivial, trivial, trivial, a79403, trivial⟩

theorem a79407 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1985.g79407 ⟨a79406, a79402, trivial, trivial, trivial, a79395, trivial⟩

theorem a79408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1985.g79408 ⟨a79407, trivial, a79386, trivial⟩

theorem a79409 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1985.g79409 ⟨trivial, trivial, trivial, trivial⟩

theorem a79410 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1985.g79410 ⟨a79409, trivial, trivial⟩

theorem a79411 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1985.g79411 ⟨trivial, trivial, trivial, trivial⟩

theorem a79412 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1985.g79412 ⟨a79411, a79410, trivial⟩

theorem a79413 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1985.g79413 ⟨trivial, trivial, trivial⟩

theorem a79414 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1985.g79414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79415 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1985.g79415 ⟨a79414, trivial, trivial, trivial, a79413, trivial⟩

theorem a79416 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1985.g79416 ⟨a79415, trivial, trivial, trivial⟩

theorem a79417 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1985.g79417 ⟨trivial, trivial, trivial⟩

theorem a79418 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79418 ⟨trivial, a79417, trivial⟩

theorem a79419 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1985.g79419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1985.g79420 ⟨a79419, a79418, trivial, trivial, trivial⟩

theorem a79421 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1985.g79421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79422 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79422 ⟨trivial, a79421, trivial⟩

theorem a79423 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1985.g79423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79424 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1985.g79424 ⟨a79423, a79422, trivial, trivial, a79420, trivial⟩

theorem a79425 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1985.g79425 ⟨a79424, a79416, trivial⟩

theorem a79426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79426 ⟨trivial, a79425, trivial⟩

theorem a79427 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1985.g79427 ⟨trivial, trivial, trivial⟩

theorem a79428 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79428 ⟨trivial, a79427, trivial⟩

theorem a79429 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1985.g79429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79430 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1985.g79430 ⟨a79429, a79428, trivial, trivial, trivial⟩

theorem a79431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1985.g79431 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79432 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1985.g79432 ⟨trivial, trivial, trivial, trivial, trivial, a79431, trivial⟩

theorem a79433 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1985.g79433 ⟨a79432, a79430, trivial⟩

theorem a79434 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1985.g79434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79435 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1985.g79435 ⟨a79434, trivial, trivial, trivial, trivial⟩

theorem a79436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1985.g79436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79437 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1985.g79437 ⟨trivial, a79436, trivial⟩

theorem a79438 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1985.g79438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79439 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1985.g79439 ⟨a79438, a79437, a79435, trivial⟩

theorem a79440 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79440 ⟨trivial, a79439, trivial⟩

theorem a79441 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1986.g79441 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79442 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1986.g79442 ⟨trivial, trivial, a79441, trivial⟩

theorem a79443 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1986.g79443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79444 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79444 ⟨trivial, a79443, trivial⟩

theorem a79445 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1986.g79445 ⟨trivial, a79444, trivial, trivial, trivial, trivial, a79442, trivial⟩

theorem a79446 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1986.g79446 ⟨a79445, a79440, trivial, trivial, trivial, a79433, trivial⟩

theorem a79447 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1986.g79447 ⟨a79446, a79426, trivial, trivial⟩

theorem a79448 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1986.g79448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79449 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1986.g79449 ⟨a79448, trivial, trivial, trivial⟩

theorem a79450 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1986.g79450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1986.g79451 ⟨a79450, a79449, trivial⟩

theorem a79452 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79452 ⟨trivial, a79451, trivial⟩

theorem a79453 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1986.g79453 ⟨trivial, trivial, trivial, trivial⟩

theorem a79454 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1986.g79454 ⟨trivial, trivial, trivial, trivial⟩

theorem a79455 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79455 ⟨trivial, a79454, trivial⟩

theorem a79456 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1986.g79456 ⟨trivial, a79455, trivial, trivial, trivial, trivial, trivial, a79453, trivial⟩

theorem a79457 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1986.g79457 ⟨a79456, a79452, trivial, trivial, trivial⟩

theorem a79458 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1986.g79458 ⟨trivial, trivial, trivial, trivial⟩

theorem a79459 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1986.g79459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79460 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1986.g79460 ⟨a79459, trivial, a79458, trivial⟩

theorem a79461 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79461 ⟨trivial, a79460, trivial⟩

theorem a79462 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1986.g79462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79463 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1986.g79463 ⟨a79462, a79461, trivial, trivial, trivial⟩

theorem a79464 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79464 ⟨trivial, a79463, trivial⟩

theorem a79465 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1986.g79465 ⟨trivial, trivial, trivial⟩

theorem a79466 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1986.g79466 ⟨trivial, a79465, trivial, trivial, trivial, trivial⟩

theorem a79467 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1986.g79467 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79468 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79468 ⟨trivial, a79467, trivial⟩

theorem a79469 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1986.g79469 ⟨trivial, a79468, trivial, trivial, trivial, trivial, a79466, trivial⟩

theorem a79470 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1986.g79470 ⟨a79469, a79464, trivial, trivial, a79457, trivial⟩

theorem a79471 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1986.g79471 ⟨a79470, a79447, trivial⟩

theorem a79472 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1986.g79472 ⟨trivial, trivial, trivial, trivial⟩

theorem a79473 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79473 ⟨trivial, a79472, trivial⟩

theorem a79474 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79474 ⟨trivial, a79473, trivial⟩

theorem a79475 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1986.g79475 ⟨a79474, a79471, trivial⟩

theorem a79476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1986.g79476 ⟨trivial, trivial, trivial, trivial⟩

theorem a79477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1986.g79477 ⟨trivial, a79476, trivial⟩

theorem a79478 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1986.g79478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1986.g79479 ⟨a79478, a79477, trivial, trivial⟩

theorem a79480 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1987.g79480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1987.g79481 ⟨a79480, a79479, trivial⟩

theorem a79482 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79482 ⟨trivial, a79481, trivial⟩

theorem a79483 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1987.g79483 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79484 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79484 ⟨trivial, a79483, trivial⟩

theorem a79485 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1987.g79485 ⟨trivial, trivial, trivial, trivial⟩

theorem a79486 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79486 ⟨trivial, a79485, trivial⟩

theorem a79487 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1987.g79487 ⟨trivial, a79486, trivial, trivial, trivial, trivial, a79484, trivial⟩

theorem a79488 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1987.g79488 ⟨a79487, a79482, trivial, trivial⟩

theorem a79489 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1987.g79489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1987.g79490 ⟨a79489, trivial, trivial⟩

theorem a79491 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79491 ⟨trivial, a79490, trivial⟩

theorem a79492 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79492 ⟨trivial, a79491, trivial⟩

theorem a79493 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1987.g79493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1987.g79494 ⟨a79493, a79492, trivial, trivial⟩

theorem a79495 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79495 ⟨trivial, a79494, trivial⟩

theorem a79496 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1987.g79496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79497 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1987.g79497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a79496, trivial⟩

theorem a79498 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1987.g79498 ⟨a79497, a79495, trivial, a79488, trivial⟩

theorem a79499 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1987.g79499 ⟨trivial, trivial, trivial, trivial⟩

theorem a79500 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1987.g79500 ⟨a79499, trivial, trivial⟩

theorem a79501 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79501 ⟨trivial, a79500, trivial⟩

theorem a79502 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1987.g79502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79503 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1987.g79503 ⟨a79502, trivial, trivial, trivial, trivial⟩

theorem a79504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1987.g79504 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79505 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1987.g79505 ⟨trivial, trivial, trivial, trivial, trivial, a79504, trivial⟩

theorem a79506 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1987.g79506 ⟨a79505, a79503, trivial⟩

theorem a79507 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79507 ⟨trivial, a79506, trivial⟩

theorem a79508 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1987.g79508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79509 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79509 ⟨trivial, a79508, trivial⟩

theorem a79510 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1987.g79510 ⟨trivial, trivial, trivial, trivial⟩

theorem a79511 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79511 ⟨trivial, a79510, trivial⟩

theorem a79512 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1987.g79512 ⟨trivial, a79511, trivial, trivial, trivial, trivial, a79509, trivial⟩

theorem a79513 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1987.g79513 ⟨a79512, a79507, trivial, trivial, trivial⟩

theorem a79514 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1987.g79514 ⟨trivial, trivial, trivial, trivial⟩

theorem a79515 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1987.g79515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79516 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1987.g79516 ⟨a79515, a79514, trivial⟩

theorem a79517 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1987.g79517 ⟨trivial, a79516, trivial⟩

theorem a79518 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1987.g79518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79519 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1987.g79519 ⟨a79518, a79517, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
