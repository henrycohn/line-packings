module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2384
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2385
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2386
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2387
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0595

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a95360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95360 ⟨trivial, trivial, trivial, trivial⟩

theorem a95361 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2384.g95361 ⟨trivial, trivial, trivial, trivial, trivial, a95360, trivial⟩

theorem a95362 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2384.g95362 ⟨a95361, a95359, trivial⟩

theorem a95363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2384.g95363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95364 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95364 ⟨trivial, a95363, trivial⟩

theorem a95365 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95365 ⟨trivial, trivial, trivial, trivial⟩

theorem a95366 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2384.g95366 ⟨trivial, trivial, trivial, trivial, trivial, a95365, trivial⟩

theorem a95367 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2384.g95367 ⟨a95366, trivial, a95364, trivial⟩

theorem a95368 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95368 ⟨trivial, a95367, trivial⟩

theorem a95369 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95369 ⟨trivial, trivial, trivial, trivial⟩

theorem a95370 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2384.g95370 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95371 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95371 ⟨trivial, a95370, trivial⟩

theorem a95372 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2384.g95372 ⟨trivial, a95371, trivial, trivial, trivial, trivial, a95369, trivial⟩

theorem a95373 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2384.g95373 ⟨a95372, a95368, trivial, trivial, trivial, trivial, a95362, trivial⟩

theorem a95374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2384.g95374 ⟨a95373, a95356, a95343, trivial, trivial⟩

theorem a95375 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95375 ⟨trivial, trivial, trivial, trivial⟩

theorem a95376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95376 ⟨trivial, trivial, trivial, trivial⟩

theorem a95377 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95377 ⟨trivial, a95376, trivial⟩

theorem a95378 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2384.g95378 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95379 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2384.g95379 ⟨a95378, a95377, trivial⟩

theorem a95380 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95380 ⟨trivial, a95379, trivial⟩

theorem a95381 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95381 ⟨trivial, trivial, trivial, trivial⟩

theorem a95382 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2384.g95382 ⟨trivial, trivial, trivial, trivial⟩

theorem a95383 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95383 ⟨trivial, a95382, trivial⟩

theorem a95384 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2384.g95384 ⟨trivial, a95383, trivial, trivial, trivial, trivial, trivial, trivial, a95381, trivial⟩

theorem a95385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2384.g95385 ⟨a95384, a95380, a95375, trivial, trivial, trivial⟩

theorem a95386 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2384.g95386 ⟨trivial, trivial, trivial⟩

theorem a95387 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2384.g95387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95388 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2384.g95388 ⟨a95387, trivial, a95386, trivial⟩

theorem a95389 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95389 ⟨trivial, a95388, trivial⟩

theorem a95390 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2384.g95390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95391 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2384.g95391 ⟨a95390, a95389, trivial, trivial, trivial, trivial⟩

theorem a95392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95392 ⟨trivial, a95391, trivial⟩

theorem a95393 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2384.g95393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95394 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2384.g95394 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95395 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2384.g95395 ⟨trivial, a95394, trivial⟩

theorem a95396 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2384.g95396 ⟨trivial, a95395, trivial, trivial, trivial, trivial, trivial, a95393, trivial⟩

theorem a95397 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2384.g95397 ⟨a95396, a95392, trivial, trivial, trivial, a95385, trivial⟩

theorem a95398 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2384.g95398 ⟨a95397, a95374, trivial⟩

theorem a95399 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2384.g95399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95400 ⟨trivial, a95399, trivial⟩

theorem a95401 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95401 ⟨trivial, a95400, trivial⟩

theorem a95402 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2385.g95402 ⟨a95401, a95398, trivial⟩

theorem a95403 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2385.g95403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95404 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2385.g95404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95405 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2385.g95405 ⟨a95404, a95403, trivial⟩

theorem a95406 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2385.g95406 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95407 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95407 ⟨trivial, a95406, trivial⟩

theorem a95408 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95408 ⟨trivial, a95407, trivial⟩

theorem a95409 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2385.g95409 ⟨trivial, a95408, a95405, trivial⟩

theorem a95410 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2385.g95410 ⟨a95409, a95402, trivial⟩

theorem a95411 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2385.g95411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2385.g95412 ⟨a95411, trivial, trivial, trivial, trivial⟩

theorem a95413 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2385.g95413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95414 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2385.g95414 ⟨a95413, a95412, trivial⟩

theorem a95415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2385.g95415 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2385.g95416 ⟨trivial, trivial, a95415, trivial⟩

theorem a95417 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95417 ⟨trivial, a95416, trivial⟩

theorem a95418 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95418 ⟨trivial, a95417, trivial⟩

theorem a95419 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2385.g95419 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95420 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95420 ⟨trivial, a95419, trivial⟩

theorem a95421 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95421 ⟨trivial, a95420, trivial⟩

theorem a95422 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95422 ⟨trivial, a95421, trivial⟩

theorem a95423 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2385.g95423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95424 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2385.g95424 ⟨a95423, a95422, trivial, trivial, trivial, trivial, a95418, trivial⟩

theorem a95425 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2385.g95425 ⟨a95424, a95414, trivial, trivial⟩

theorem a95426 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2385.g95426 ⟨trivial, trivial, trivial⟩

theorem a95427 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2385.g95427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2385.g95428 ⟨a95427, a95426, trivial, trivial⟩

theorem a95429 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95429 ⟨trivial, a95428, trivial⟩

theorem a95430 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2385.g95430 ⟨trivial, trivial, trivial, trivial⟩

theorem a95431 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95431 ⟨trivial, a95430, trivial⟩

theorem a95432 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95432 ⟨trivial, a95431, trivial⟩

theorem a95433 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95433 ⟨trivial, a95432, trivial⟩

theorem a95434 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2385.g95434 ⟨trivial, a95433, trivial, trivial, trivial⟩

theorem a95435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2385.g95435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95436 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95436 ⟨trivial, a95435, trivial⟩

theorem a95437 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95437 ⟨trivial, a95436, trivial⟩

theorem a95438 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2385.g95438 ⟨trivial, a95437, trivial⟩

theorem a95439 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2385.g95439 ⟨trivial, a95438, trivial, trivial, trivial⟩

theorem a95440 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95440 ⟨trivial, a95439, trivial⟩

theorem a95441 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2386.g95441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95442 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2386.g95442 ⟨a95441, a95440, trivial, trivial, trivial, trivial, a95434, trivial⟩

theorem a95443 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2386.g95443 ⟨a95442, a95429, a95425, trivial⟩

theorem a95444 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2386.g95444 ⟨trivial, trivial, trivial⟩

theorem a95445 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95445 ⟨trivial, trivial, trivial, trivial⟩

theorem a95446 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2386.g95446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95447 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95447 ⟨trivial, a95446, trivial⟩

theorem a95448 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95448 ⟨trivial, trivial, trivial, trivial⟩

theorem a95449 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2386.g95449 ⟨trivial, trivial, trivial, trivial, trivial, a95448, trivial⟩

theorem a95450 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2386.g95450 ⟨a95449, a95447, trivial⟩

theorem a95451 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95451 ⟨trivial, a95450, trivial⟩

theorem a95452 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2386.g95452 ⟨trivial, trivial, trivial⟩

theorem a95453 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95453 ⟨trivial, trivial, trivial, trivial⟩

theorem a95454 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95454 ⟨trivial, a95453, trivial⟩

theorem a95455 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2386.g95455 ⟨trivial, a95454, trivial, trivial, trivial, trivial, trivial, a95452, trivial⟩

theorem a95456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2386.g95456 ⟨a95455, a95451, a95445, trivial, trivial, trivial⟩

theorem a95457 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2386.g95457 ⟨trivial, trivial, trivial⟩

theorem a95458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95458 ⟨trivial, a95457, trivial⟩

theorem a95459 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95459 ⟨trivial, a95458, trivial⟩

theorem a95460 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2386.g95460 ⟨trivial, trivial, trivial⟩

theorem a95461 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2386.g95461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95462 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2386.g95462 ⟨a95461, a95460, trivial⟩

theorem a95463 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95463 ⟨trivial, a95462, trivial⟩

theorem a95464 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95464 ⟨trivial, trivial, trivial, trivial⟩

theorem a95465 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2386.g95465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a95464, trivial⟩

theorem a95466 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2386.g95466 ⟨a95465, a95463, a95459, trivial, trivial, trivial⟩

theorem a95467 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95467 ⟨trivial, a95466, trivial⟩

theorem a95468 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2386.g95468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95469 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2386.g95469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95470 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2386.g95470 ⟨trivial, a95469, trivial⟩

theorem a95471 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2386.g95471 ⟨trivial, a95470, trivial, trivial, trivial, trivial, a95468, trivial⟩

theorem a95472 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2386.g95472 ⟨a95471, a95467, a95456, trivial⟩

theorem a95473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95473 ⟨trivial, trivial, trivial, trivial⟩

theorem a95474 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2386.g95474 ⟨a95473, trivial⟩

theorem a95475 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2386.g95475 ⟨a95474, a95472, trivial⟩

theorem a95476 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95476 ⟨trivial, trivial, trivial, trivial⟩

theorem a95477 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2386.g95477 ⟨trivial, trivial, trivial, trivial⟩

theorem a95478 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2386.g95478 ⟨a95477, trivial⟩

theorem a95479 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2386.g95479 ⟨trivial, a95478, a95476, trivial⟩

theorem a95480 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2387.g95480 ⟨a95479, a95475, trivial⟩

theorem a95481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2387.g95481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2387.g95482 ⟨trivial, trivial, trivial, a95481, trivial⟩

theorem a95483 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95483 ⟨trivial, a95482, trivial⟩

theorem a95484 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2387.g95484 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95485 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2387.g95485 ⟨a95484, a95483, trivial⟩

theorem a95486 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95486 ⟨trivial, a95485, trivial⟩

theorem a95487 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2387.g95487 ⟨trivial, trivial, trivial⟩

theorem a95488 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2387.g95488 ⟨trivial, trivial, trivial⟩

theorem a95489 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2387.g95489 ⟨trivial, trivial, a95488, trivial⟩

theorem a95490 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95490 ⟨trivial, a95489, trivial⟩

theorem a95491 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2387.g95491 ⟨trivial, a95490, trivial, trivial, trivial, trivial, trivial, a95487, trivial⟩

theorem a95492 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2387.g95492 ⟨a95491, a95486, trivial, trivial, trivial⟩

theorem a95493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2387.g95493 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95494 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2387.g95494 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95495 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95495 ⟨trivial, a95494, trivial⟩

theorem a95496 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2387.g95496 ⟨trivial, a95495, trivial, trivial, trivial, a95493, trivial⟩

theorem a95497 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2387.g95497 ⟨a95496, a95492, trivial⟩

theorem a95498 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95498 ⟨trivial, a95497, trivial⟩

theorem a95499 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2387.g95499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95500 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95500 ⟨trivial, a95499, trivial⟩

theorem a95501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95501 ⟨trivial, a95500, trivial⟩

theorem a95502 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95502 ⟨trivial, a95501, trivial⟩

theorem a95503 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2387.g95503 ⟨trivial, a95502, trivial, trivial, trivial⟩

theorem a95504 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2387.g95504 ⟨trivial, trivial, trivial⟩

theorem a95505 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95505 ⟨trivial, a95504, trivial⟩

theorem a95506 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95506 ⟨trivial, a95505, trivial⟩

theorem a95507 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2387.g95507 ⟨trivial, a95506, trivial, trivial, trivial⟩

theorem a95508 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95508 ⟨trivial, a95507, trivial⟩

theorem a95509 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2387.g95509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95510 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2387.g95510 ⟨a95509, a95508, trivial, a95503, trivial⟩

theorem a95511 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2387.g95511 ⟨trivial, trivial, trivial⟩

theorem a95512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2387.g95512 ⟨trivial, a95511, trivial, trivial, trivial, trivial, trivial⟩

theorem a95513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2387.g95513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95514 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95514 ⟨trivial, a95513, trivial⟩

theorem a95515 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2387.g95515 ⟨trivial, a95514, trivial, a95512, trivial⟩

theorem a95516 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2387.g95516 ⟨a95515, trivial⟩

theorem a95517 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95517 ⟨trivial, a95516, trivial⟩

theorem a95518 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2387.g95518 ⟨trivial, trivial, trivial⟩

theorem a95519 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2387.g95519 ⟨trivial, a95518, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
