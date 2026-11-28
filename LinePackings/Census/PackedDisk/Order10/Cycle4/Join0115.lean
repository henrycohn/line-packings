module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0460
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0461
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0462
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0463
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0114

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a18400 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0460.g18400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18401 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0460.g18401 ⟨a18400, trivial, a18399, trivial⟩

theorem a18402 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18402 ⟨trivial, a18401, trivial⟩

theorem a18403 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18403 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18404 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18404 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18405 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18405 ⟨trivial, a18404, trivial⟩

theorem a18406 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0460.g18406 ⟨trivial, a18405, trivial, trivial, trivial, trivial, a18403, trivial⟩

theorem a18407 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0460.g18407 ⟨a18406, a18402, a18398, trivial⟩

theorem a18408 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18408 ⟨trivial, a18407, trivial⟩

theorem a18409 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18409 ⟨trivial, trivial, trivial, trivial⟩

theorem a18410 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18410 ⟨trivial, a18409, trivial⟩

theorem a18411 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0460.g18411 ⟨trivial, a18410, trivial, trivial, trivial⟩

theorem a18412 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18413 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18413 ⟨trivial, a18412, trivial⟩

theorem a18414 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0460.g18414 ⟨trivial, a18413, trivial, trivial, trivial⟩

theorem a18415 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18415 ⟨trivial, a18414, trivial⟩

theorem a18416 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0460.g18416 ⟨trivial, a18415, trivial, trivial, trivial, trivial, a18411, trivial⟩

theorem a18417 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0460.g18417 ⟨a18416, a18408, trivial, trivial, trivial, a18396, trivial⟩

theorem a18418 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0460.g18418 ⟨a18417, a18383, a18354, trivial⟩

theorem a18419 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0460.g18419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18420 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0460.g18420 ⟨a18419, trivial, trivial⟩

theorem a18421 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0460.g18421 ⟨trivial, trivial, trivial⟩

theorem a18422 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18422 ⟨trivial, a18421, trivial⟩

theorem a18423 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0460.g18423 ⟨trivial, a18422, a18420, trivial⟩

theorem a18424 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18424 ⟨trivial, a18423, trivial⟩

theorem a18425 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0460.g18425 ⟨a18424, a18418, trivial⟩

theorem a18426 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18426 ⟨trivial, trivial, trivial, trivial⟩

theorem a18427 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0460.g18427 ⟨a18426, trivial⟩

theorem a18428 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18429 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0460.g18429 ⟨trivial, trivial, trivial, a18428, trivial⟩

theorem a18430 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0460.g18430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18431 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0460.g18431 ⟨a18430, trivial, a18429, trivial⟩

theorem a18432 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0460.g18432 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18433 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0460.g18433 ⟨a18432, a18431, trivial⟩

theorem a18434 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18434 ⟨trivial, a18433, trivial⟩

theorem a18435 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18435 ⟨trivial, trivial, trivial, trivial⟩

theorem a18436 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18436 ⟨trivial, a18435, trivial⟩

theorem a18437 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0460.g18437 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18438 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18438 ⟨trivial, trivial, trivial, trivial⟩

theorem a18439 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0460.g18439 ⟨trivial, trivial, a18438, trivial⟩

theorem a18440 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18440 ⟨trivial, a18439, trivial⟩

theorem a18441 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0461.g18441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18442 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 10 Block0461.g18442 ⟨a18441, a18440, trivial, a18437, trivial, a18436, trivial⟩

theorem a18443 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0461.g18443 ⟨a18442, a18434, a18427, trivial⟩

theorem a18444 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0461.g18444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18445 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0461.g18445 ⟨a18444, trivial, trivial⟩

theorem a18446 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0461.g18446 ⟨trivial, trivial, a18445, trivial⟩

theorem a18447 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0461.g18447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18448 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0461.g18448 ⟨a18447, trivial, trivial⟩

theorem a18449 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0461.g18449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18450 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0461.g18450 ⟨a18449, a18448, trivial⟩

theorem a18451 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0461.g18451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18452 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0461.g18452 ⟨a18451, trivial, trivial, trivial⟩

theorem a18453 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0461.g18453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18454 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0461.g18454 ⟨a18453, a18452, trivial⟩

theorem a18455 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18455 ⟨trivial, a18454, trivial⟩

theorem a18456 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18456 ⟨trivial, trivial, trivial, trivial⟩

theorem a18457 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0461.g18457 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18458 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18458 ⟨trivial, trivial, trivial, trivial⟩

theorem a18459 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18459 ⟨trivial, trivial, trivial, trivial⟩

theorem a18460 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0461.g18460 ⟨trivial, trivial, a18459, trivial⟩

theorem a18461 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18461 ⟨trivial, a18460, trivial⟩

theorem a18462 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0461.g18462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18463 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0461.g18463 ⟨a18462, a18461, a18458, a18457, trivial, trivial, a18456, trivial⟩

theorem a18464 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0461.g18464 ⟨a18463, a18455, a18450, trivial⟩

theorem a18465 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18465 ⟨trivial, a18464, trivial⟩

theorem a18466 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0461.g18466 ⟨trivial, trivial, trivial⟩

theorem a18467 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18467 ⟨trivial, a18466, trivial⟩

theorem a18468 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0461.g18468 ⟨trivial, a18467, trivial, trivial, trivial⟩

theorem a18469 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18469 ⟨trivial, trivial, trivial, trivial⟩

theorem a18470 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18470 ⟨trivial, a18469, trivial⟩

theorem a18471 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0461.g18471 ⟨trivial, a18470, trivial, trivial, trivial⟩

theorem a18472 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18472 ⟨trivial, a18471, trivial⟩

theorem a18473 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0461.g18473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18474 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0461.g18474 ⟨a18473, a18472, trivial, trivial, trivial, trivial, trivial, a18468, trivial⟩

theorem a18475 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0461.g18475 ⟨a18474, a18465, a18446, a18443, trivial⟩

theorem a18476 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18476 ⟨trivial, trivial, trivial, trivial⟩

theorem a18477 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18477 ⟨trivial, a18476, trivial⟩

theorem a18478 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0461.g18478 ⟨trivial, trivial, a18477, trivial⟩

theorem a18479 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18479 ⟨trivial, trivial, trivial, trivial⟩

theorem a18480 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0462.g18480 ⟨a18479, trivial⟩

theorem a18481 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18481 ⟨trivial, a18480, trivial⟩

theorem a18482 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0462.g18482 ⟨trivial, a18481, a18478, trivial⟩

theorem a18483 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0462.g18483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18484 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0462.g18484 ⟨a18483, trivial, trivial⟩

theorem a18485 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18485 ⟨trivial, a18484, trivial⟩

theorem a18486 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0462.g18486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18487 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0462.g18487 ⟨a18486, a18485, trivial, trivial, trivial⟩

theorem a18488 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0462.g18488 ⟨trivial, trivial, trivial⟩

theorem a18489 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18489 ⟨trivial, a18488, trivial⟩

theorem a18490 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0462.g18490 ⟨trivial, a18489, trivial, trivial, trivial⟩

theorem a18491 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18491 ⟨trivial, a18490, trivial⟩

theorem a18492 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0462.g18492 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18493 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0462.g18493 ⟨trivial, trivial, trivial, trivial, trivial, a18492, trivial⟩

theorem a18494 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0462.g18494 ⟨a18493, a18491, a18487, trivial⟩

theorem a18495 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18496 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0462.g18496 ⟨a18495, trivial, trivial⟩

theorem a18497 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18497 ⟨trivial, trivial, trivial, trivial⟩

theorem a18498 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18498 ⟨trivial, trivial, trivial, trivial⟩

theorem a18499 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0462.g18499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18500 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0462.g18500 ⟨a18499, a18498, trivial, trivial⟩

theorem a18501 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18501 ⟨trivial, a18500, trivial⟩

theorem a18502 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18502 ⟨trivial, trivial, trivial, trivial⟩

theorem a18503 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18504 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18504 ⟨trivial, a18503, trivial⟩

theorem a18505 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0462.g18505 ⟨trivial, a18504, trivial, trivial, trivial, a18502, trivial⟩

theorem a18506 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0462.g18506 ⟨a18505, a18501, a18497, a18496, trivial⟩

theorem a18507 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18507 ⟨trivial, trivial, trivial, trivial⟩

theorem a18508 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18508 ⟨trivial, trivial, trivial, trivial⟩

theorem a18509 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18509 ⟨trivial, a18508, trivial⟩

theorem a18510 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18510 ⟨trivial, a18509, trivial⟩

theorem a18511 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0462.g18511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18512 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0462.g18512 ⟨a18511, trivial, trivial, trivial⟩

theorem a18513 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18513 ⟨trivial, a18512, trivial⟩

theorem a18514 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18515 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18515 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18516 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18516 ⟨trivial, a18515, trivial⟩

theorem a18517 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0462.g18517 ⟨trivial, a18516, trivial, trivial, trivial, trivial, a18514, trivial⟩

theorem a18518 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0462.g18518 ⟨a18517, a18513, a18510, a18507, trivial⟩

theorem a18519 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18519 ⟨trivial, a18518, trivial⟩

theorem a18520 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0463.g18520 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18521 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0463.g18521 ⟨trivial, trivial, trivial⟩

theorem a18522 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0463.g18522 ⟨trivial, a18521, trivial, trivial, trivial, trivial⟩

theorem a18523 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18523 ⟨trivial, a18522, trivial⟩

theorem a18524 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0463.g18524 ⟨trivial, a18523, trivial, trivial, trivial, a18520, trivial⟩

theorem a18525 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0463.g18525 ⟨a18524, a18519, a18506, trivial⟩

theorem a18526 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18526 ⟨trivial, trivial, trivial, trivial⟩

theorem a18527 : GoodAt (mkPar 10 4) tab10 [1, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18527 ⟨trivial, a18526, trivial⟩

theorem a18528 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0463.g18528 ⟨a18527, a18525, trivial⟩

theorem a18529 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18529 ⟨trivial, trivial, trivial, trivial⟩

theorem a18530 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18530 ⟨trivial, trivial, trivial, trivial⟩

theorem a18531 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18531 ⟨trivial, a18530, trivial⟩

theorem a18532 : GoodAt (mkPar 10 4) tab10 [2, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0463.g18532 ⟨trivial, a18531, a18529, trivial⟩

theorem a18533 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0463.g18533 ⟨a18532, a18528, a18494, trivial⟩

theorem a18534 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0463.g18534 ⟨trivial, trivial, trivial⟩

theorem a18535 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0463.g18535 ⟨trivial, a18534, trivial, trivial, trivial⟩

theorem a18536 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0463.g18536 ⟨a18535, trivial⟩

theorem a18537 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18537 ⟨trivial, trivial, trivial, trivial⟩

theorem a18538 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18539 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0463.g18539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a18538, trivial⟩

theorem a18540 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0463.g18540 ⟨a18539, a18537, trivial⟩

theorem a18541 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18541 ⟨trivial, a18540, trivial⟩

theorem a18542 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0463.g18542 ⟨trivial, trivial, trivial⟩

theorem a18543 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18543 ⟨trivial, trivial, trivial, trivial⟩

theorem a18544 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18544 ⟨trivial, a18543, trivial⟩

theorem a18545 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0463.g18545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18546 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0463.g18546 ⟨a18545, a18544, trivial, trivial, trivial, a18542, trivial⟩

theorem a18547 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0463.g18547 ⟨a18546, a18541, a18536, trivial⟩

theorem a18548 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0463.g18548 ⟨trivial, trivial, trivial⟩

theorem a18549 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0463.g18549 ⟨trivial, trivial, a18548, trivial⟩

theorem a18550 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0463.g18550 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18551 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0463.g18551 ⟨a18550, trivial, trivial⟩

theorem a18552 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18552 ⟨trivial, trivial, trivial, trivial⟩

theorem a18553 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0463.g18553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18554 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0463.g18554 ⟨a18553, a18552, trivial⟩

theorem a18555 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18555 ⟨trivial, a18554, trivial⟩

theorem a18556 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18556 ⟨trivial, trivial, trivial, trivial⟩

theorem a18557 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18557 ⟨trivial, trivial, trivial, trivial⟩

theorem a18558 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18558 ⟨trivial, a18557, trivial⟩

theorem a18559 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0463.g18559 ⟨trivial, a18558, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
