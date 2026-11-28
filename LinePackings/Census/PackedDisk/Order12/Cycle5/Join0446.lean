module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1784
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1785
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1786
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1787
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0445

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a71360 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71360 ⟨trivial, a71359, trivial⟩

theorem a71361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1784.g71361 ⟨trivial, trivial, trivial⟩

theorem a71362 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71362 ⟨trivial, a71361, trivial⟩

theorem a71363 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1784.g71363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71364 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1784.g71364 ⟨a71363, a71362, trivial, trivial⟩

theorem a71365 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1784.g71365 ⟨trivial, trivial, trivial⟩

theorem a71366 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1784.g71366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71367 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1784.g71367 ⟨a71366, trivial, trivial⟩

theorem a71368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71368 ⟨trivial, a71367, trivial⟩

theorem a71369 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71369 ⟨trivial, a71368, trivial⟩

theorem a71370 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1784.g71370 ⟨trivial, trivial, trivial, trivial⟩

theorem a71371 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71371 ⟨trivial, a71370, trivial⟩

theorem a71372 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1784.g71372 ⟨trivial, a71371, trivial, trivial, trivial, trivial, trivial⟩

theorem a71373 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1784.g71373 ⟨a71372, a71369, a71365, trivial⟩

theorem a71374 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71374 ⟨trivial, a71373, trivial⟩

theorem a71375 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1784.g71375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71376 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1784.g71376 ⟨a71375, a71374, trivial, trivial, trivial, a71364, trivial⟩

theorem a71377 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1784.g71377 ⟨a71376, a71360, a71338, trivial⟩

theorem a71378 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1784.g71378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71379 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1784.g71379 ⟨a71378, trivial, trivial, trivial, trivial, trivial⟩

theorem a71380 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1784.g71380 ⟨a71379, trivial, trivial⟩

theorem a71381 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1784.g71381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1784.g71382 ⟨a71381, a71380, trivial⟩

theorem a71383 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71383 ⟨trivial, a71382, trivial⟩

theorem a71384 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1784.g71384 ⟨trivial, trivial, trivial, trivial⟩

theorem a71385 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71385 ⟨trivial, a71384, trivial⟩

theorem a71386 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1784.g71386 ⟨trivial, a71385, trivial, trivial, trivial, trivial, trivial⟩

theorem a71387 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1784.g71387 ⟨a71386, a71383, trivial, trivial⟩

theorem a71388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1784.g71388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71389 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1784.g71389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71390 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71390 ⟨trivial, a71389, trivial⟩

theorem a71391 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1784.g71391 ⟨trivial, a71390, trivial, trivial, a71388, trivial⟩

theorem a71392 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1784.g71392 ⟨a71391, a71387, trivial⟩

theorem a71393 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1784.g71393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71394 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1784.g71394 ⟨a71393, trivial, trivial⟩

theorem a71395 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1784.g71395 ⟨trivial, a71394, trivial⟩

theorem a71396 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1784.g71396 ⟨trivial, a71395, trivial, trivial, trivial⟩

theorem a71397 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1784.g71397 ⟨a71396, trivial, trivial⟩

theorem a71398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1784.g71398 ⟨trivial, trivial, trivial⟩

theorem a71399 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1784.g71399 ⟨trivial, trivial, trivial⟩

theorem a71400 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71400 ⟨trivial, a71399, trivial⟩

theorem a71401 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71401 ⟨trivial, a71400, trivial⟩

theorem a71402 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1785.g71403 ⟨a71402, a71401, trivial, trivial, trivial, a71398, trivial⟩

theorem a71404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1785.g71404 ⟨a71403, trivial, trivial⟩

theorem a71405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1785.g71405 ⟨trivial, trivial, trivial⟩

theorem a71406 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71406 ⟨trivial, a71405, trivial⟩

theorem a71407 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1785.g71408 ⟨a71407, a71406, trivial, trivial⟩

theorem a71409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1785.g71409 ⟨trivial, trivial, trivial⟩

theorem a71410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71410 ⟨trivial, a71409, trivial⟩

theorem a71411 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71412 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1785.g71412 ⟨a71411, a71410, trivial, trivial⟩

theorem a71413 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71413 ⟨trivial, a71412, trivial⟩

theorem a71414 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71414 ⟨trivial, a71413, trivial⟩

theorem a71415 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71416 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1785.g71416 ⟨a71415, trivial, trivial⟩

theorem a71417 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71417 ⟨trivial, a71416, trivial⟩

theorem a71418 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1785.g71418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71419 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1785.g71419 ⟨a71418, a71417, a71414, trivial, trivial, a71408, trivial⟩

theorem a71420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1785.g71420 ⟨a71419, a71404, trivial⟩

theorem a71421 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71421 ⟨trivial, a71420, trivial⟩

theorem a71422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1785.g71422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71423 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1785.g71423 ⟨a71422, trivial, trivial⟩

theorem a71424 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1785.g71425 ⟨a71424, a71423, trivial⟩

theorem a71426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71427 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1785.g71427 ⟨a71426, trivial, trivial⟩

theorem a71428 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71429 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1785.g71429 ⟨a71428, trivial, trivial⟩

theorem a71430 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71430 ⟨trivial, a71429, trivial⟩

theorem a71431 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71432 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1785.g71432 ⟨a71431, a71430, a71427, trivial⟩

theorem a71433 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71433 ⟨trivial, a71432, trivial⟩

theorem a71434 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1785.g71434 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71435 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1785.g71435 ⟨trivial, a71434, trivial⟩

theorem a71436 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1785.g71436 ⟨trivial, a71435, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71437 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1785.g71437 ⟨a71436, a71433, trivial, trivial, trivial, a71425, trivial⟩

theorem a71438 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1785.g71438 ⟨a71437, a71421, a71397, trivial⟩

theorem a71439 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1785.g71439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1786.g71440 ⟨a71439, trivial, trivial⟩

theorem a71441 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71441 ⟨trivial, a71440, trivial⟩

theorem a71442 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1786.g71442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71443 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1786.g71443 ⟨a71442, a71441, trivial, trivial, trivial⟩

theorem a71444 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1786.g71444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71445 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1786.g71445 ⟨a71444, trivial, trivial, trivial⟩

theorem a71446 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71446 ⟨trivial, a71445, trivial⟩

theorem a71447 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1786.g71447 ⟨trivial, a71446, trivial, trivial, trivial⟩

theorem a71448 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71448 ⟨trivial, a71447, trivial⟩

theorem a71449 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1786.g71449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71450 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1786.g71450 ⟨a71449, a71448, trivial, trivial, a71443, trivial⟩

theorem a71451 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1786.g71451 ⟨a71450, a71438, trivial⟩

theorem a71452 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1786.g71452 ⟨trivial, trivial, trivial, trivial⟩

theorem a71453 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71453 ⟨trivial, a71452, trivial⟩

theorem a71454 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1786.g71454 ⟨a71453, trivial⟩

theorem a71455 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1786.g71455 ⟨a71454, a71451, trivial⟩

theorem a71456 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1786.g71456 ⟨trivial, trivial, trivial, trivial⟩

theorem a71457 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71457 ⟨trivial, a71456, trivial⟩

theorem a71458 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1786.g71458 ⟨trivial, trivial, trivial, trivial⟩

theorem a71459 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71459 ⟨trivial, a71458, trivial⟩

theorem a71460 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1786.g71460 ⟨a71459, trivial⟩

theorem a71461 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1786.g71461 ⟨trivial, a71460, a71457, trivial⟩

theorem a71462 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1786.g71462 ⟨a71461, a71455, a71392, trivial⟩

theorem a71463 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1786.g71463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71464 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1786.g71464 ⟨trivial, trivial, a71463, trivial⟩

theorem a71465 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1786.g71465 ⟨a71464, trivial⟩

theorem a71466 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1786.g71466 ⟨trivial, a71465, trivial, trivial, trivial, trivial⟩

theorem a71467 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1786.g71467 ⟨a71466, trivial, trivial, trivial⟩

theorem a71468 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1786.g71468 ⟨a71467, trivial⟩

theorem a71469 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1786.g71469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71470 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1786.g71470 ⟨a71469, trivial, trivial⟩

theorem a71471 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71471 ⟨trivial, a71470, trivial⟩

theorem a71472 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1786.g71472 ⟨trivial, trivial, trivial, trivial⟩

theorem a71473 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71473 ⟨trivial, a71472, trivial⟩

theorem a71474 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1786.g71474 ⟨trivial, a71473, trivial, trivial, trivial, trivial, trivial⟩

theorem a71475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1786.g71475 ⟨a71474, a71471, trivial, trivial⟩

theorem a71476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1786.g71476 ⟨a71475, a71468, trivial⟩

theorem a71477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1786.g71477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71478 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1786.g71478 ⟨a71477, trivial, trivial⟩

theorem a71479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1786.g71479 ⟨trivial, a71478, trivial⟩

theorem a71480 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1787.g71480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71481 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1787.g71481 ⟨a71480, trivial, trivial⟩

theorem a71482 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1787.g71482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1787.g71483 ⟨a71482, trivial, trivial⟩

theorem a71484 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71484 ⟨trivial, a71483, trivial⟩

theorem a71485 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1787.g71485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71486 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1787.g71486 ⟨a71485, a71484, a71481, trivial⟩

theorem a71487 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71487 ⟨trivial, a71486, trivial⟩

theorem a71488 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1787.g71488 ⟨trivial, trivial, trivial, trivial⟩

theorem a71489 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1787.g71489 ⟨trivial, trivial, a71488, trivial⟩

theorem a71490 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1787.g71490 ⟨trivial, trivial, trivial, trivial⟩

theorem a71491 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71491 ⟨trivial, a71490, trivial⟩

theorem a71492 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1787.g71492 ⟨trivial, a71491, trivial, trivial, trivial⟩

theorem a71493 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71493 ⟨trivial, a71492, trivial⟩

theorem a71494 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 87 Block1787.g71494 ⟨trivial, a71493, trivial, a71489, trivial, trivial, trivial, trivial⟩

theorem a71495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1787.g71495 ⟨a71494, a71487, trivial, trivial, a71479, trivial⟩

theorem a71496 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1787.g71496 ⟨a71495, a71476, trivial⟩

theorem a71497 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1787.g71497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71498 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1787.g71498 ⟨a71497, trivial, trivial, trivial⟩

theorem a71499 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71499 ⟨trivial, a71498, trivial⟩

theorem a71500 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71500 ⟨trivial, a71499, trivial⟩

theorem a71501 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1787.g71501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71502 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1787.g71502 ⟨a71501, trivial⟩

theorem a71503 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71503 ⟨trivial, a71502, trivial⟩

theorem a71504 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1787.g71504 ⟨trivial, trivial, a71503, trivial, trivial, trivial, trivial, trivial⟩

theorem a71505 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1787.g71505 ⟨a71504, a71500, trivial, trivial, trivial⟩

theorem a71506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1787.g71506 ⟨a71505, trivial, trivial⟩

theorem a71507 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1787.g71507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1787.g71508 ⟨a71507, trivial, trivial, trivial, trivial⟩

theorem a71509 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1787.g71509 ⟨a71508, a71506, trivial⟩

theorem a71510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1787.g71510 ⟨trivial, trivial, trivial, trivial⟩

theorem a71511 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1787.g71511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71512 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1787.g71512 ⟨a71511, trivial, trivial⟩

theorem a71513 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71513 ⟨trivial, a71512, trivial⟩

theorem a71514 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1787.g71514 ⟨trivial, a71513, trivial, trivial⟩

theorem a71515 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71515 ⟨trivial, a71514, trivial⟩

theorem a71516 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1787.g71516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71517 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1787.g71517 ⟨trivial, trivial, trivial, trivial⟩

theorem a71518 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71518 ⟨trivial, a71517, trivial⟩

theorem a71519 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1787.g71519 ⟨trivial, a71518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
