module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1884
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1885
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1886
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1887
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0465
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0466
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0468
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0469
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0470

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a75360 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1884.g75360 ⟨trivial, trivial, trivial, trivial, trivial, a75359, trivial⟩

theorem a75361 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1884.g75361 ⟨a75360, a75358, a75356, trivial⟩

theorem a75362 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75362 ⟨trivial, a75361, trivial⟩

theorem a75363 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1884.g75363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75364 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75364 ⟨trivial, trivial, trivial, trivial⟩

theorem a75365 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1884.g75365 ⟨trivial, trivial, trivial, a75364, trivial⟩

theorem a75366 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75366 ⟨trivial, a75365, trivial⟩

theorem a75367 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block1884.g75367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75368 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1884.g75368 ⟨a75367, a75366, trivial, trivial, trivial, trivial, trivial, trivial, a75363, trivial⟩

theorem a75369 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1884.g75369 ⟨a75368, a75362, a75350, a75348, trivial⟩

theorem a75370 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75370 ⟨trivial, trivial, trivial, trivial⟩

theorem a75371 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75371 ⟨trivial, trivial, trivial, trivial⟩

theorem a75372 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75372 ⟨trivial, trivial, trivial, trivial⟩

theorem a75373 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75373 ⟨trivial, a75372, trivial⟩

theorem a75374 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1884.g75374 ⟨trivial, a75373, trivial, a75371, trivial⟩

theorem a75375 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75375 ⟨trivial, trivial, trivial, trivial⟩

theorem a75376 : GoodAt (mkPar 12 5) tab12 [3, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75376 ⟨trivial, a75375, trivial⟩

theorem a75377 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block1884.g75377 ⟨trivial, a75376, trivial, a75374, a75370, trivial⟩

theorem a75378 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75378 ⟨trivial, trivial, trivial, trivial⟩

theorem a75379 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1884.g75379 ⟨trivial, trivial, trivial, trivial⟩

theorem a75380 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75380 ⟨trivial, a75379, trivial⟩

theorem a75381 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1884.g75381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75382 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1884.g75382 ⟨a75381, a75380, trivial, a75378, trivial⟩

theorem a75383 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1884.g75383 ⟨trivial, trivial, trivial⟩

theorem a75384 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1884.g75384 ⟨trivial, trivial, trivial⟩

theorem a75385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75385 ⟨trivial, a75384, trivial⟩

theorem a75386 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75386 ⟨trivial, a75385, trivial⟩

theorem a75387 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1884.g75387 ⟨trivial, a75386, trivial, trivial⟩

theorem a75388 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1884.g75388 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75389 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1884.g75389 ⟨a75388, trivial, trivial⟩

theorem a75390 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75390 ⟨trivial, a75389, trivial⟩

theorem a75391 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1884.g75391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75392 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1884.g75392 ⟨a75391, trivial, a75390, trivial⟩

theorem a75393 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75393 ⟨trivial, a75392, trivial⟩

theorem a75394 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1884.g75394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75395 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75395 ⟨trivial, a75394, trivial⟩

theorem a75396 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1884.g75396 ⟨trivial, a75395, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75397 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1884.g75397 ⟨a75396, a75393, trivial, a75387, trivial⟩

theorem a75398 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1884.g75398 ⟨trivial, a75397, trivial⟩

theorem a75399 : GoodAt (mkPar 12 5) tab12 [3, 6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1884.g75399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75400 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1885.g75400 ⟨a75399, a75398, a75383, a75382, trivial⟩

theorem a75401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1885.g75401 ⟨trivial, trivial, trivial⟩

theorem a75402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1885.g75402 ⟨a75401, trivial⟩

theorem a75403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75403 ⟨trivial, a75402, trivial⟩

theorem a75404 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1885.g75404 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1885.g75405 ⟨a75404, trivial, trivial, trivial⟩

theorem a75406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1885.g75406 ⟨trivial, trivial, a75405, trivial⟩

theorem a75407 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1885.g75407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75408 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1885.g75408 ⟨a75407, a75406, trivial⟩

theorem a75409 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1885.g75409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1885.g75410 ⟨a75409, a75408, trivial⟩

theorem a75411 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75411 ⟨trivial, a75410, trivial⟩

theorem a75412 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1885.g75412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75413 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1885.g75413 ⟨a75412, a75411, a75403, trivial⟩

theorem a75414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1885.g75414 ⟨trivial, trivial, trivial⟩

theorem a75415 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1885.g75415 ⟨trivial, trivial, a75414, trivial⟩

theorem a75416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1885.g75416 ⟨trivial, trivial, trivial⟩

theorem a75417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75417 ⟨trivial, a75416, trivial⟩

theorem a75418 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1885.g75418 ⟨trivial, trivial, trivial, trivial⟩

theorem a75419 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1885.g75419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1885.g75420 ⟨a75419, a75418, trivial, trivial⟩

theorem a75421 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1885.g75421 ⟨a75420, a75417, trivial⟩

theorem a75422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1885.g75422 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75423 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1885.g75423 ⟨a75422, a75421, trivial⟩

theorem a75424 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1885.g75424 ⟨trivial, trivial, trivial⟩

theorem a75425 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75425 ⟨trivial, a75424, trivial⟩

theorem a75426 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75426 ⟨trivial, a75425, trivial⟩

theorem a75427 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1885.g75427 ⟨trivial, trivial, trivial, trivial⟩

theorem a75428 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1885.g75428 ⟨trivial, trivial, trivial, trivial, trivial, a75427, trivial⟩

theorem a75429 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1885.g75429 ⟨a75428, a75426, a75423, trivial⟩

theorem a75430 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75430 ⟨trivial, a75429, trivial⟩

theorem a75431 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1885.g75431 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75432 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1885.g75432 ⟨trivial, trivial, trivial, trivial⟩

theorem a75433 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1885.g75433 ⟨trivial, trivial, trivial, a75432, trivial⟩

theorem a75434 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75434 ⟨trivial, a75433, trivial⟩

theorem a75435 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1885.g75435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75436 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1885.g75436 ⟨a75435, a75434, trivial, trivial, trivial, trivial, trivial, a75431, trivial⟩

theorem a75437 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1885.g75437 ⟨a75436, a75430, a75415, a75413, trivial⟩

theorem a75438 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1885.g75438 ⟨trivial, a75437, trivial⟩

theorem a75439 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1885.g75439 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75440 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1886.g75440 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75441 : GoodAt (mkPar 12 5) tab12 [3, 0, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75441 ⟨trivial, a75440, trivial⟩

theorem a75442 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1886.g75442 ⟨trivial, a75441, trivial, trivial, a75439, trivial⟩

theorem a75443 : GoodAt (mkPar 12 5) tab12 [4, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1886.g75443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75444 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1886.g75444 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75445 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1886.g75445 ⟨trivial, trivial, trivial, trivial⟩

theorem a75446 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75446 ⟨trivial, a75445, trivial⟩

theorem a75447 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1886.g75447 ⟨trivial, a75446, trivial, trivial, trivial⟩

theorem a75448 : GoodAt (mkPar 12 5) tab12 [2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1886.g75448 ⟨a75447, trivial⟩

theorem a75449 : GoodAt (mkPar 12 5) tab12 [1, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1886.g75449 ⟨trivial, a75448, trivial, a75444, trivial⟩

theorem a75450 : GoodAt (mkPar 12 5) tab12 [0, 3, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1886.g75450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75451 : GoodAt (mkPar 12 5) tab12 [3, 6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75451 ⟨trivial, a75450, trivial⟩

theorem a75452 : GoodAt (mkPar 12 5) tab12 [6, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block1886.g75452 ⟨trivial, a75451, trivial, a75449, trivial, trivial⟩

theorem a75453 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 7, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1886.g75453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75454 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 7, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75454 ⟨trivial, a75453, trivial⟩

theorem a75455 : GoodAt (mkPar 12 5) tab12 [0, 2, 7, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1886.g75455 ⟨trivial, a75454, trivial, trivial, trivial, trivial⟩

theorem a75456 : GoodAt (mkPar 12 5) tab12 [2, 7, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75456 ⟨trivial, a75455, trivial⟩

theorem a75457 : GoodAt (mkPar 12 5) tab12 [7, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1886.g75457 ⟨trivial, a75456, trivial, trivial, trivial⟩

theorem a75458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1886.g75458 ⟨trivial, trivial, trivial⟩

theorem a75459 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75459 ⟨trivial, a75458, trivial⟩

theorem a75460 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1886.g75460 ⟨trivial, a75459, trivial, trivial, trivial⟩

theorem a75461 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1886.g75461 ⟨trivial, trivial, trivial⟩

theorem a75462 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1886.g75462 ⟨trivial, trivial, trivial, a75461, trivial⟩

theorem a75463 : GoodAt (mkPar 12 5) tab12 [3, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75463 ⟨trivial, a75462, trivial⟩

theorem a75464 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1886.g75464 ⟨trivial, a75463, trivial, trivial, a75460, trivial⟩

theorem a75465 : GoodAt (mkPar 12 5) tab12 [9, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75465 ⟨trivial, a75464, trivial⟩

theorem a75466 : GoodAt (mkPar 12 5) tab12 [10, 9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1886.g75466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75467 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 302 Block1886.g75467 ⟨a75466, a75465, trivial, a75457, a75452, trivial, a75443, trivial, trivial, trivial, a75442, trivial⟩

theorem a75468 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block1886.g75468 ⟨a75467, a75438, trivial, a75400, a75377, trivial, trivial, trivial, trivial, a75369, trivial⟩

theorem a75469 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block1886.g75469 ⟨a75468, a75332, trivial, a75202, a75148, trivial, trivial, a75128, trivial⟩

theorem a75470 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1886.g75470 ⟨a75469, a74989, a74664, a74532, trivial⟩

theorem a75471 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1886.g75471 ⟨trivial, trivial, trivial⟩

theorem a75472 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75472 ⟨trivial, a75471, trivial⟩

theorem a75473 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1886.g75473 ⟨trivial, a75472, trivial, trivial⟩

theorem a75474 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1886.g75474 ⟨trivial, trivial, trivial, trivial⟩

theorem a75475 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75475 ⟨trivial, a75474, trivial⟩

theorem a75476 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1886.g75476 ⟨trivial, a75475, trivial, trivial⟩

theorem a75477 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1886.g75477 ⟨a75476, trivial, trivial⟩

theorem a75478 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1886.g75478 ⟨trivial, trivial, trivial, trivial⟩

theorem a75479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1886.g75479 ⟨trivial, a75478, trivial⟩

theorem a75480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75480 ⟨a75479, trivial⟩

theorem a75481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1887.g75481 ⟨trivial, a75480, trivial⟩

theorem a75482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75482 ⟨a75481, trivial⟩

theorem a75483 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75483 ⟨a75482, trivial⟩

theorem a75484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1887.g75484 ⟨trivial, a75483, trivial⟩

theorem a75485 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1887.g75485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75486 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1887.g75486 ⟨a75485, trivial, trivial, trivial, trivial⟩

theorem a75487 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1887.g75487 ⟨a75486, a75484, trivial⟩

theorem a75488 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1887.g75488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1887.g75489 ⟨a75488, trivial, trivial, trivial⟩

theorem a75490 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1887.g75490 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75491 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1887.g75491 ⟨a75490, trivial, trivial⟩

theorem a75492 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1887.g75492 ⟨trivial, a75491, trivial⟩

theorem a75493 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1887.g75493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75494 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1887.g75494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a75493, trivial⟩

theorem a75495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1887.g75495 ⟨a75494, a75492, trivial, trivial, a75489, trivial⟩

theorem a75496 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1887.g75496 ⟨a75495, a75487, trivial⟩

theorem a75497 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1887.g75497 ⟨trivial, trivial, trivial⟩

theorem a75498 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1887.g75498 ⟨trivial, a75497, trivial, trivial⟩

theorem a75499 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1887.g75499 ⟨a75498, trivial, a75496, trivial⟩

theorem a75500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1887.g75500 ⟨trivial, trivial, trivial⟩

theorem a75501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75501 ⟨a75500, trivial⟩

theorem a75502 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1887.g75502 ⟨trivial, a75501, trivial⟩

theorem a75503 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75503 ⟨a75502, trivial⟩

theorem a75504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75504 ⟨a75503, trivial⟩

theorem a75505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1887.g75505 ⟨a75504, trivial⟩

theorem a75506 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1887.g75506 ⟨trivial, trivial, trivial, trivial⟩

theorem a75507 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1887.g75507 ⟨a75506, a75505, trivial⟩

theorem a75508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1887.g75508 ⟨trivial, trivial, trivial, trivial⟩

theorem a75509 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1887.g75509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75510 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1887.g75510 ⟨a75509, trivial, trivial⟩

theorem a75511 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1887.g75511 ⟨trivial, a75510, trivial⟩

theorem a75512 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1887.g75512 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75513 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1887.g75513 ⟨a75512, a75511, trivial, a75508, trivial⟩

theorem a75514 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1887.g75514 ⟨a75513, a75507, trivial⟩

theorem a75515 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1887.g75515 ⟨trivial, a75514, trivial⟩

theorem a75516 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1887.g75516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75517 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1887.g75517 ⟨a75516, a75515, a75499, trivial⟩

theorem a75518 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1887.g75518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75519 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1887.g75519 ⟨a75518, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
