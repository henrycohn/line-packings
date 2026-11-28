module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1584
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1585
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1586
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1587
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0395

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a63360 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1584.g63360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63361 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1584.g63361 ⟨a63360, trivial⟩

theorem a63362 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1584.g63362 ⟨trivial, a63361, trivial, trivial, trivial, trivial⟩

theorem a63363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1584.g63363 ⟨a63362, trivial, trivial, trivial⟩

theorem a63364 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1584.g63364 ⟨a63363, a63359, trivial⟩

theorem a63365 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1584.g63365 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63366 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1584.g63366 ⟨a63365, trivial, trivial, trivial⟩

theorem a63367 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1584.g63367 ⟨a63366, a63364, trivial⟩

theorem a63368 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1584.g63368 ⟨trivial, trivial, trivial⟩

theorem a63369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63369 ⟨trivial, a63368, trivial⟩

theorem a63370 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63370 ⟨trivial, a63369, trivial⟩

theorem a63371 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1584.g63371 ⟨trivial, trivial, trivial, trivial⟩

theorem a63372 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1584.g63372 ⟨trivial, trivial, trivial, trivial⟩

theorem a63373 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1584.g63373 ⟨trivial, trivial, trivial, trivial⟩

theorem a63374 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63374 ⟨trivial, a63373, trivial⟩

theorem a63375 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63375 ⟨trivial, a63374, trivial⟩

theorem a63376 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1584.g63376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63377 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1584.g63377 ⟨a63376, a63375, a63372, trivial, trivial, trivial, a63371, trivial⟩

theorem a63378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1584.g63378 ⟨a63377, trivial, trivial, a63370, trivial⟩

theorem a63379 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1584.g63379 ⟨a63378, a63367, trivial⟩

theorem a63380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1584.g63380 ⟨trivial, trivial, trivial, trivial⟩

theorem a63381 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63381 ⟨trivial, a63380, trivial⟩

theorem a63382 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63382 ⟨trivial, a63381, trivial⟩

theorem a63383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63383 ⟨trivial, a63382, trivial⟩

theorem a63384 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1584.g63384 ⟨trivial, trivial, trivial⟩

theorem a63385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63385 ⟨trivial, a63384, trivial⟩

theorem a63386 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63386 ⟨trivial, a63385, trivial⟩

theorem a63387 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1584.g63387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63388 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1584.g63388 ⟨a63387, a63386, a63383, trivial⟩

theorem a63389 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1584.g63389 ⟨trivial, trivial, trivial⟩

theorem a63390 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63390 ⟨trivial, a63389, trivial⟩

theorem a63391 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63391 ⟨trivial, a63390, trivial⟩

theorem a63392 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1584.g63392 ⟨trivial, trivial, trivial, trivial⟩

theorem a63393 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1584.g63393 ⟨trivial, a63392, trivial⟩

theorem a63394 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1584.g63394 ⟨trivial, a63393, trivial, trivial, trivial⟩

theorem a63395 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1584.g63395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63394, trivial⟩

theorem a63396 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1584.g63396 ⟨a63395, a63391, trivial, trivial, a63388, trivial⟩

theorem a63397 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1584.g63397 ⟨a63396, a63379, trivial⟩

theorem a63398 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1584.g63398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63399 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1584.g63399 ⟨a63398, trivial, trivial, trivial, trivial⟩

theorem a63400 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1585.g63400 ⟨a63399, trivial, trivial⟩

theorem a63401 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1585.g63401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63402 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1585.g63402 ⟨a63401, trivial, trivial⟩

theorem a63403 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1585.g63403 ⟨trivial, trivial, trivial, trivial⟩

theorem a63404 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63404 ⟨trivial, a63403, trivial⟩

theorem a63405 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1585.g63405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63406 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1585.g63406 ⟨a63405, a63404, trivial, trivial, a63402, trivial⟩

theorem a63407 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1585.g63407 ⟨a63406, a63400, trivial⟩

theorem a63408 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1585.g63408 ⟨trivial, trivial, trivial⟩

theorem a63409 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63409 ⟨trivial, a63408, trivial⟩

theorem a63410 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1585.g63410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63411 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1585.g63411 ⟨a63410, a63409, trivial, trivial⟩

theorem a63412 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1585.g63412 ⟨trivial, trivial, trivial, trivial⟩

theorem a63413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1585.g63413 ⟨trivial, trivial, trivial, trivial⟩

theorem a63414 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63414 ⟨trivial, a63413, trivial⟩

theorem a63415 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1585.g63415 ⟨trivial, a63414, a63412, trivial⟩

theorem a63416 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63416 ⟨trivial, a63415, trivial⟩

theorem a63417 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1585.g63417 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63418 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1585.g63418 ⟨trivial, trivial, trivial⟩

theorem a63419 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1585.g63419 ⟨trivial, a63418, trivial, trivial, trivial, trivial, a63417, trivial⟩

theorem a63420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1585.g63420 ⟨a63419, a63416, trivial, trivial, a63411, trivial⟩

theorem a63421 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1585.g63421 ⟨a63420, a63407, trivial⟩

theorem a63422 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63422 ⟨trivial, a63421, trivial⟩

theorem a63423 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1585.g63423 ⟨trivial, trivial, trivial, trivial⟩

theorem a63424 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1585.g63424 ⟨a63423, a63422, trivial⟩

theorem a63425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1585.g63425 ⟨trivial, trivial, trivial⟩

theorem a63426 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63426 ⟨trivial, a63425, trivial⟩

theorem a63427 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1585.g63427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1585.g63428 ⟨a63427, trivial, trivial, trivial⟩

theorem a63429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1585.g63429 ⟨a63428, a63426, trivial⟩

theorem a63430 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1585.g63430 ⟨trivial, trivial, trivial⟩

theorem a63431 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1585.g63431 ⟨trivial, trivial, trivial, trivial⟩

theorem a63432 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1585.g63432 ⟨trivial, a63431, trivial⟩

theorem a63433 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1585.g63433 ⟨trivial, a63432, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63434 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1585.g63434 ⟨a63433, trivial, trivial, a63430, trivial⟩

theorem a63435 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1585.g63435 ⟨a63434, a63429, trivial⟩

theorem a63436 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1585.g63436 ⟨trivial, trivial, trivial⟩

theorem a63437 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1585.g63437 ⟨trivial, trivial, trivial⟩

theorem a63438 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1585.g63438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63439 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1585.g63439 ⟨a63438, a63437, a63436, trivial⟩

theorem a63440 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63440 ⟨trivial, trivial, trivial⟩

theorem a63441 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63441 ⟨trivial, a63440, trivial⟩

theorem a63442 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1586.g63442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63443 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63443 ⟨trivial, trivial, trivial⟩

theorem a63444 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1586.g63444 ⟨trivial, a63443, trivial, trivial, trivial, trivial, trivial, a63442, trivial⟩

theorem a63445 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1586.g63445 ⟨a63444, a63441, trivial, trivial, a63439, trivial⟩

theorem a63446 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1586.g63446 ⟨a63445, a63435, trivial⟩

theorem a63447 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63447 ⟨trivial, a63446, trivial⟩

theorem a63448 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1586.g63448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63449 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63449 ⟨trivial, a63448, trivial⟩

theorem a63450 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63450 ⟨trivial, a63449, trivial⟩

theorem a63451 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63451 ⟨trivial, a63450, trivial⟩

theorem a63452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1586.g63452 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63453 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1586.g63453 ⟨a63452, a63451, trivial⟩

theorem a63454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63454 ⟨trivial, trivial, trivial⟩

theorem a63455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63455 ⟨trivial, a63454, trivial⟩

theorem a63456 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63456 ⟨trivial, a63455, trivial⟩

theorem a63457 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1586.g63457 ⟨trivial, trivial, trivial, trivial⟩

theorem a63458 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1586.g63458 ⟨trivial, trivial, trivial, trivial, trivial, a63457, trivial⟩

theorem a63459 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1586.g63459 ⟨a63458, a63456, a63453, trivial⟩

theorem a63460 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1586.g63460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63461 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1586.g63461 ⟨a63460, trivial, trivial⟩

theorem a63462 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63462 ⟨trivial, a63461, trivial⟩

theorem a63463 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1586.g63463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63464 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1586.g63464 ⟨a63463, a63462, trivial, trivial⟩

theorem a63465 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63465 ⟨trivial, trivial, trivial⟩

theorem a63466 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1586.g63466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63467 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1586.g63467 ⟨a63466, a63465, trivial, trivial⟩

theorem a63468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63468 ⟨trivial, a63467, trivial⟩

theorem a63469 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63469 ⟨trivial, trivial, trivial⟩

theorem a63470 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1586.g63470 ⟨trivial, a63469, trivial, trivial, trivial, trivial, trivial⟩

theorem a63471 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1586.g63471 ⟨a63470, a63468, a63464, trivial⟩

theorem a63472 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63472 ⟨trivial, a63471, trivial⟩

theorem a63473 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63473 ⟨trivial, a63472, trivial⟩

theorem a63474 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63474 ⟨trivial, trivial, trivial⟩

theorem a63475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1586.g63475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63476 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1586.g63476 ⟨a63475, a63474, trivial⟩

theorem a63477 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1586.g63477 ⟨trivial, trivial, trivial⟩

theorem a63478 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1586.g63478 ⟨trivial, a63477, trivial⟩

theorem a63479 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1586.g63479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63480 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1587.g63480 ⟨a63479, a63478, a63476, trivial⟩

theorem a63481 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63481 ⟨trivial, a63480, trivial⟩

theorem a63482 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1587.g63482 ⟨trivial, trivial, trivial, trivial⟩

theorem a63483 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1587.g63483 ⟨trivial, trivial, trivial, a63482, trivial⟩

theorem a63484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1587.g63484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63485 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1587.g63485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63486 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63486 ⟨trivial, a63485, trivial⟩

theorem a63487 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1587.g63487 ⟨trivial, a63486, trivial, a63484, trivial⟩

theorem a63488 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1587.g63488 ⟨a63487, trivial⟩

theorem a63489 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63489 ⟨trivial, a63488, trivial⟩

theorem a63490 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1587.g63490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63491 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63491 ⟨trivial, a63490, trivial⟩

theorem a63492 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 78 Block1587.g63492 ⟨trivial, a63491, a63489, trivial, trivial, trivial, a63483, trivial⟩

theorem a63493 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1587.g63493 ⟨a63492, a63481, a63473, trivial, trivial, trivial, a63459, trivial⟩

theorem a63494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1587.g63494 ⟨a63493, a63447, a63424, trivial, trivial, a63397, trivial⟩

theorem a63495 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1587.g63495 ⟨a63494, trivial, trivial⟩

theorem a63496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1587.g63496 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1587.g63497 ⟨a63496, trivial⟩

theorem a63498 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1587.g63498 ⟨a63497, trivial, trivial⟩

theorem a63499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63499 ⟨trivial, a63498, trivial⟩

theorem a63500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63500 ⟨trivial, a63499, trivial⟩

theorem a63501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63501 ⟨trivial, a63500, trivial⟩

theorem a63502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1587.g63502 ⟨trivial, trivial, trivial⟩

theorem a63503 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1587.g63503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63504 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1587.g63504 ⟨a63503, trivial, trivial, a63502, trivial⟩

theorem a63505 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1587.g63505 ⟨a63504, a63501, trivial⟩

theorem a63506 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1587.g63506 ⟨trivial, trivial, trivial, trivial⟩

theorem a63507 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1587.g63507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63508 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1587.g63508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63507, trivial⟩

theorem a63509 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1587.g63509 ⟨a63508, trivial, trivial, trivial, a63506, trivial⟩

theorem a63510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1587.g63510 ⟨a63509, a63505, trivial⟩

theorem a63511 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63511 ⟨trivial, a63510, trivial⟩

theorem a63512 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1587.g63512 ⟨trivial, trivial, trivial⟩

theorem a63513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1587.g63513 ⟨trivial, trivial, a63512, trivial⟩

theorem a63514 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1587.g63514 ⟨trivial, trivial, trivial⟩

theorem a63515 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1587.g63515 ⟨trivial, trivial, trivial, trivial⟩

theorem a63516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63516 ⟨trivial, a63515, trivial⟩

theorem a63517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63517 ⟨trivial, a63516, trivial⟩

theorem a63518 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63518 ⟨trivial, a63517, trivial⟩

theorem a63519 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1587.g63519 ⟨trivial, a63518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
