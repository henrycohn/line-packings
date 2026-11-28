module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1460
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1461
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1462
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1463
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0364

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a58400 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1460.g58400 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1460.g58401 ⟨a58400, a58399, trivial⟩

theorem a58402 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1460.g58402 ⟨trivial, trivial, trivial, trivial⟩

theorem a58403 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58403 ⟨trivial, a58402, trivial⟩

theorem a58404 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1460.g58404 ⟨trivial, trivial, trivial⟩

theorem a58405 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58405 ⟨trivial, a58404, trivial⟩

theorem a58406 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1460.g58406 ⟨trivial, trivial, trivial, trivial⟩

theorem a58407 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1460.g58407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a58406, trivial⟩

theorem a58408 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1460.g58408 ⟨a58407, a58405, a58403, trivial, trivial, a58401, trivial⟩

theorem a58409 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1460.g58409 ⟨a58408, trivial, trivial⟩

theorem a58410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1460.g58410 ⟨trivial, trivial, trivial⟩

theorem a58411 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58411 ⟨trivial, a58410, trivial⟩

theorem a58412 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1460.g58412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58413 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1460.g58413 ⟨a58412, a58411, trivial, trivial⟩

theorem a58414 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1460.g58414 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58415 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1460.g58415 ⟨a58414, trivial, trivial, trivial, trivial, a58413, trivial⟩

theorem a58416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1460.g58416 ⟨a58415, trivial, a58409, trivial⟩

theorem a58417 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58417 ⟨trivial, a58416, trivial⟩

theorem a58418 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1460.g58418 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58419 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1460.g58419 ⟨a58418, trivial, trivial⟩

theorem a58420 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1460.g58420 ⟨trivial, trivial, trivial, a58419, trivial⟩

theorem a58421 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1460.g58421 ⟨trivial, trivial, trivial⟩

theorem a58422 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58422 ⟨trivial, a58421, trivial⟩

theorem a58423 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1460.g58423 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58424 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1460.g58424 ⟨a58423, a58422, trivial, trivial⟩

theorem a58425 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1460.g58425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58426 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1460.g58426 ⟨a58425, trivial, trivial, a58424, trivial⟩

theorem a58427 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58427 ⟨trivial, a58426, trivial⟩

theorem a58428 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1460.g58428 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58429 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58429 ⟨trivial, a58428, trivial⟩

theorem a58430 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1460.g58430 ⟨trivial, a58429, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58431 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1460.g58431 ⟨a58430, a58427, trivial, trivial, trivial, trivial, a58420, trivial⟩

theorem a58432 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1460.g58432 ⟨a58431, a58417, trivial, trivial, trivial⟩

theorem a58433 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1460.g58433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58434 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1460.g58434 ⟨trivial, a58433, trivial⟩

theorem a58435 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1460.g58435 ⟨a58434, a58432, trivial⟩

theorem a58436 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1460.g58436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58437 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1460.g58437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58438 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1460.g58438 ⟨a58437, trivial, trivial⟩

theorem a58439 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1460.g58439 ⟨trivial, trivial, a58438, trivial⟩

theorem a58440 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58440 ⟨trivial, a58439, trivial⟩

theorem a58441 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1461.g58441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58442 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 5 Block1461.g58442 ⟨a58441, a58440, trivial, a58436, trivial, trivial⟩

theorem a58443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1461.g58443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58444 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1461.g58444 ⟨a58443, trivial, trivial⟩

theorem a58445 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1461.g58445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58446 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1461.g58446 ⟨a58445, trivial, trivial, a58444, trivial⟩

theorem a58447 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58447 ⟨trivial, a58446, trivial⟩

theorem a58448 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1461.g58448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58449 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1461.g58449 ⟨a58448, a58447, trivial, trivial, trivial, trivial⟩

theorem a58450 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58450 ⟨trivial, a58449, trivial⟩

theorem a58451 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1461.g58451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58452 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1461.g58452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58453 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58453 ⟨trivial, a58452, trivial⟩

theorem a58454 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1461.g58454 ⟨trivial, a58453, trivial, trivial, trivial, trivial, trivial, a58451, trivial⟩

theorem a58455 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1461.g58455 ⟨a58454, a58450, trivial, trivial, trivial, trivial, a58442, trivial⟩

theorem a58456 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1461.g58456 ⟨a58455, a58435, trivial, trivial, a58396, trivial⟩

theorem a58457 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1461.g58457 ⟨a58456, a58348, trivial⟩

theorem a58458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1461.g58458 ⟨trivial, trivial, trivial⟩

theorem a58459 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1461.g58459 ⟨trivial, trivial, trivial⟩

theorem a58460 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1461.g58460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58461 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1461.g58461 ⟨a58460, a58459, trivial, trivial, a58458, trivial⟩

theorem a58462 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1461.g58462 ⟨a58461, trivial, trivial⟩

theorem a58463 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1461.g58463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1461.g58464 ⟨a58463, a58462, trivial⟩

theorem a58465 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58465 ⟨trivial, a58464, trivial⟩

theorem a58466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1461.g58466 ⟨trivial, trivial, trivial⟩

theorem a58467 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1461.g58467 ⟨trivial, trivial, trivial, trivial⟩

theorem a58468 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58468 ⟨trivial, a58467, trivial⟩

theorem a58469 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1461.g58469 ⟨trivial, a58468, trivial, trivial, trivial, a58466, trivial⟩

theorem a58470 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1461.g58470 ⟨a58469, a58465, trivial, trivial⟩

theorem a58471 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1461.g58471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58472 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1461.g58472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58473 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58473 ⟨trivial, a58472, trivial⟩

theorem a58474 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1461.g58474 ⟨trivial, a58473, trivial, trivial, a58471, trivial⟩

theorem a58475 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1461.g58475 ⟨a58474, a58470, trivial⟩

theorem a58476 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1461.g58476 ⟨trivial, a58475, trivial⟩

theorem a58477 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1461.g58477 ⟨a58476, a58457, trivial⟩

theorem a58478 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1461.g58478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1461.g58479 ⟨a58478, trivial, trivial, trivial, trivial⟩

theorem a58480 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1462.g58480 ⟨trivial, trivial, a58479, trivial⟩

theorem a58481 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1462.g58481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1462.g58482 ⟨a58481, a58480, trivial⟩

theorem a58483 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1462.g58483 ⟨trivial, trivial, trivial⟩

theorem a58484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1462.g58484 ⟨trivial, a58483, trivial, trivial, trivial⟩

theorem a58485 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1462.g58485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58486 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1462.g58486 ⟨a58485, a58484, trivial⟩

theorem a58487 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58487 ⟨trivial, a58486, trivial⟩

theorem a58488 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58488 ⟨trivial, a58487, trivial⟩

theorem a58489 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1462.g58489 ⟨trivial, trivial, trivial, trivial⟩

theorem a58490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1462.g58490 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58491 ⟨trivial, a58490, trivial⟩

theorem a58492 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1462.g58492 ⟨trivial, a58491, trivial, trivial⟩

theorem a58493 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58493 ⟨trivial, a58492, trivial⟩

theorem a58494 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58494 ⟨trivial, a58493, trivial⟩

theorem a58495 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1462.g58495 ⟨trivial, trivial, trivial⟩

theorem a58496 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58496 ⟨trivial, a58495, trivial⟩

theorem a58497 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1462.g58497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58498 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1462.g58498 ⟨a58497, a58496, a58494, trivial, trivial, trivial, trivial, a58489, trivial⟩

theorem a58499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1462.g58499 ⟨a58498, a58488, trivial, trivial, a58482, trivial⟩

theorem a58500 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1462.g58500 ⟨a58499, trivial, trivial⟩

theorem a58501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1462.g58501 ⟨trivial, trivial, trivial⟩

theorem a58502 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58502 ⟨trivial, a58501, trivial⟩

theorem a58503 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1462.g58503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1462.g58504 ⟨a58503, a58502, trivial, trivial⟩

theorem a58505 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1462.g58505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58506 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1462.g58506 ⟨a58505, trivial, trivial, trivial, a58504, trivial⟩

theorem a58507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1462.g58507 ⟨a58506, a58500, trivial⟩

theorem a58508 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1462.g58508 ⟨trivial, trivial, trivial⟩

theorem a58509 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58509 ⟨trivial, a58508, trivial⟩

theorem a58510 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1462.g58510 ⟨a58509, a58507, trivial⟩

theorem a58511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1462.g58511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58512 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1462.g58512 ⟨a58511, trivial, trivial⟩

theorem a58513 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58513 ⟨trivial, a58512, trivial⟩

theorem a58514 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1462.g58514 ⟨trivial, trivial, trivial, trivial⟩

theorem a58515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1462.g58515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58516 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1462.g58516 ⟨a58515, trivial, trivial⟩

theorem a58517 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1462.g58517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58518 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1462.g58518 ⟨a58517, trivial, a58516, trivial⟩

theorem a58519 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1462.g58519 ⟨trivial, a58518, trivial⟩

theorem a58520 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1463.g58520 ⟨trivial, trivial, trivial, trivial⟩

theorem a58521 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1463.g58521 ⟨trivial, trivial, trivial, a58520, trivial⟩

theorem a58522 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58522 ⟨trivial, a58521, trivial⟩

theorem a58523 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1463.g58523 ⟨trivial, a58522, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58524 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1463.g58524 ⟨a58523, a58519, a58514, trivial, trivial, a58513, trivial⟩

theorem a58525 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1463.g58525 ⟨a58524, a58510, trivial, trivial⟩

theorem a58526 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1463.g58526 ⟨trivial, trivial, trivial, trivial⟩

theorem a58527 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1463.g58527 ⟨trivial, trivial, trivial, trivial⟩

theorem a58528 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58528 ⟨trivial, a58527, trivial⟩

theorem a58529 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1463.g58529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1463.g58530 ⟨a58529, a58528, trivial⟩

theorem a58531 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1463.g58531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58532 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1463.g58532 ⟨a58531, trivial, trivial⟩

theorem a58533 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58533 ⟨trivial, a58532, trivial⟩

theorem a58534 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58534 ⟨trivial, a58533, trivial⟩

theorem a58535 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1463.g58535 ⟨trivial, trivial, trivial, trivial⟩

theorem a58536 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58536 ⟨trivial, a58535, trivial⟩

theorem a58537 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58537 ⟨trivial, a58536, trivial⟩

theorem a58538 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 223 Block1463.g58538 ⟨trivial, trivial, a58537, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58539 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1463.g58539 ⟨a58538, a58534, trivial, trivial, a58530, trivial⟩

theorem a58540 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1463.g58540 ⟨a58539, trivial, trivial⟩

theorem a58541 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1463.g58541 ⟨trivial, trivial, trivial, trivial⟩

theorem a58542 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1463.g58542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58543 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1463.g58543 ⟨a58542, trivial, trivial, trivial, a58541, trivial⟩

theorem a58544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1463.g58544 ⟨a58543, a58540, trivial⟩

theorem a58545 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58545 ⟨trivial, a58544, trivial⟩

theorem a58546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1463.g58546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58547 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1463.g58547 ⟨a58546, trivial, trivial⟩

theorem a58548 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1463.g58548 ⟨trivial, trivial, a58547, trivial⟩

theorem a58549 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1463.g58549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1463.g58550 ⟨a58549, trivial, trivial⟩

theorem a58551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58551 ⟨trivial, a58550, trivial⟩

theorem a58552 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1463.g58552 ⟨trivial, a58551, trivial, trivial⟩

theorem a58553 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58553 ⟨trivial, a58552, trivial⟩

theorem a58554 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58554 ⟨trivial, a58553, trivial⟩

theorem a58555 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1463.g58555 ⟨trivial, a58554, trivial, trivial⟩

theorem a58556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1463.g58556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58557 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1463.g58557 ⟨a58556, trivial, trivial⟩

theorem a58558 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1463.g58558 ⟨trivial, trivial, a58557, trivial⟩

theorem a58559 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1463.g58559 ⟨trivial, a58558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
