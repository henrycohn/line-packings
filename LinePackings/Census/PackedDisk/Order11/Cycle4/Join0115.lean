module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0460
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0461
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0462
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0463
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0114

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a18400 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18400 ⟨trivial, a18399, trivial⟩

theorem a18401 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18401 ⟨trivial, a18400, trivial⟩

theorem a18402 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0460.g18402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18403 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0460.g18403 ⟨a18402, a18401, trivial, trivial, a18398, trivial⟩

theorem a18404 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0460.g18404 ⟨a18403, a18397, trivial⟩

theorem a18405 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18405 ⟨trivial, a18404, trivial⟩

theorem a18406 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18406 ⟨trivial, trivial, trivial, trivial⟩

theorem a18407 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0460.g18407 ⟨a18406, a18405, trivial⟩

theorem a18408 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18408 ⟨trivial, trivial, trivial, trivial⟩

theorem a18409 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0460.g18409 ⟨trivial, trivial, a18408, trivial⟩

theorem a18410 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18410 ⟨trivial, trivial, trivial, trivial⟩

theorem a18411 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18411 ⟨trivial, a18410, trivial⟩

theorem a18412 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0460.g18412 ⟨trivial, a18411, a18409, trivial, trivial⟩

theorem a18413 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0460.g18413 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18414 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0460.g18414 ⟨a18413, trivial, trivial⟩

theorem a18415 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0460.g18415 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18416 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0460.g18416 ⟨a18415, trivial, trivial, trivial⟩

theorem a18417 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0460.g18417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18418 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0460.g18418 ⟨a18417, trivial, trivial, trivial⟩

theorem a18419 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18419 ⟨trivial, a18418, trivial⟩

theorem a18420 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18421 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18421 ⟨trivial, a18420, trivial⟩

theorem a18422 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0460.g18422 ⟨trivial, a18421, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18423 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0460.g18423 ⟨a18422, a18419, trivial, a18416, trivial⟩

theorem a18424 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18424 ⟨trivial, a18423, trivial⟩

theorem a18425 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0460.g18425 ⟨trivial, a18424, a18414, trivial⟩

theorem a18426 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18427 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0460.g18427 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18428 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0460.g18428 ⟨a18427, trivial, a18426, trivial⟩

theorem a18429 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0460.g18429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18430 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0460.g18430 ⟨a18429, trivial, a18428, trivial⟩

theorem a18431 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18431 ⟨trivial, a18430, trivial⟩

theorem a18432 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0460.g18432 ⟨trivial, trivial, trivial, trivial⟩

theorem a18433 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0460.g18433 ⟨trivial, trivial, trivial, a18432, trivial⟩

theorem a18434 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18434 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18435 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0460.g18435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18436 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18436 ⟨trivial, a18435, trivial⟩

theorem a18437 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0460.g18437 ⟨trivial, a18436, trivial, trivial, trivial, trivial⟩

theorem a18438 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0460.g18438 ⟨trivial, a18437, trivial⟩

theorem a18439 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0460.g18439 ⟨trivial, a18438, trivial, trivial⟩

theorem a18440 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0461.g18440 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18441 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18441 ⟨trivial, a18440, trivial⟩

theorem a18442 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0461.g18442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18443 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0461.g18443 ⟨a18442, a18441, a18439, a18434, trivial, trivial, a18433, trivial⟩

theorem a18444 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0461.g18444 ⟨a18443, a18431, a18425, a18412, trivial, trivial⟩

theorem a18445 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0461.g18445 ⟨a18444, a18407, a18390, trivial⟩

theorem a18446 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0461.g18446 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18447 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0461.g18447 ⟨a18446, trivial, trivial⟩

theorem a18448 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0461.g18448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18449 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0461.g18449 ⟨a18448, trivial, trivial, trivial, trivial, trivial⟩

theorem a18450 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0461.g18450 ⟨a18449, a18447, trivial⟩

theorem a18451 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0461.g18451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18452 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0461.g18452 ⟨a18451, trivial, trivial⟩

theorem a18453 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18453 ⟨trivial, a18452, trivial⟩

theorem a18454 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18454 ⟨trivial, a18453, trivial⟩

theorem a18455 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18455 ⟨trivial, trivial, trivial, trivial⟩

theorem a18456 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18456 ⟨trivial, a18455, trivial⟩

theorem a18457 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18457 ⟨trivial, a18456, trivial⟩

theorem a18458 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0461.g18458 ⟨trivial, trivial, trivial⟩

theorem a18459 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18459 ⟨trivial, a18458, trivial⟩

theorem a18460 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0461.g18460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18461 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0461.g18461 ⟨a18460, a18459, a18457, trivial, trivial, trivial⟩

theorem a18462 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0461.g18462 ⟨a18461, a18454, trivial, trivial⟩

theorem a18463 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0461.g18463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18464 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0461.g18464 ⟨a18463, trivial, trivial, trivial⟩

theorem a18465 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0461.g18465 ⟨trivial, trivial, trivial, trivial⟩

theorem a18466 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18466 ⟨trivial, a18465, trivial⟩

theorem a18467 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18467 ⟨trivial, a18466, trivial⟩

theorem a18468 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0461.g18468 ⟨trivial, trivial, trivial⟩

theorem a18469 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18469 ⟨trivial, a18468, trivial⟩

theorem a18470 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0461.g18470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18471 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0461.g18471 ⟨a18470, a18469, trivial, trivial, trivial⟩

theorem a18472 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18472 ⟨trivial, a18471, trivial⟩

theorem a18473 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0461.g18473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18474 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0461.g18474 ⟨a18473, a18472, a18467, trivial, a18464, trivial⟩

theorem a18475 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0461.g18475 ⟨a18474, a18462, trivial⟩

theorem a18476 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0461.g18476 ⟨trivial, a18475, trivial⟩

theorem a18477 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0461.g18477 ⟨trivial, trivial, trivial⟩

theorem a18478 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0461.g18478 ⟨trivial, trivial, a18477, trivial⟩

theorem a18479 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0461.g18479 ⟨a18478, a18476, a18450, trivial⟩

theorem a18480 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18480 ⟨trivial, trivial, trivial, trivial⟩

theorem a18481 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0462.g18481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18482 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0462.g18482 ⟨a18481, a18480, trivial, trivial⟩

theorem a18483 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18483 ⟨trivial, trivial, trivial, trivial⟩

theorem a18484 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18484 ⟨trivial, trivial, trivial, trivial⟩

theorem a18485 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0462.g18485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18486 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18487 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18487 ⟨trivial, a18486, trivial⟩

theorem a18488 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0462.g18488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18489 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0462.g18489 ⟨a18488, a18487, trivial, a18485, trivial, trivial, a18484, trivial⟩

theorem a18490 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0462.g18490 ⟨a18489, a18483, a18482, trivial⟩

theorem a18491 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18491 ⟨trivial, trivial, trivial, trivial⟩

theorem a18492 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18492 ⟨trivial, trivial, trivial, trivial⟩

theorem a18493 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0462.g18493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18494 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0462.g18494 ⟨a18493, trivial, trivial, trivial⟩

theorem a18495 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18495 ⟨trivial, trivial, trivial, trivial⟩

theorem a18496 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0462.g18496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18497 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0462.g18497 ⟨a18496, trivial, a18495, trivial⟩

theorem a18498 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18498 ⟨trivial, a18497, trivial⟩

theorem a18499 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18500 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18500 ⟨trivial, a18499, trivial⟩

theorem a18501 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0462.g18501 ⟨trivial, a18500, trivial, trivial, trivial, trivial, trivial⟩

theorem a18502 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0462.g18502 ⟨a18501, a18498, trivial, a18494, trivial⟩

theorem a18503 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18503 ⟨trivial, a18502, trivial⟩

theorem a18504 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0462.g18504 ⟨trivial, a18503, a18492, trivial⟩

theorem a18505 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0462.g18505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18506 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0462.g18506 ⟨a18505, trivial, trivial, trivial⟩

theorem a18507 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18507 ⟨trivial, trivial, trivial, trivial⟩

theorem a18508 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0462.g18508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18509 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0462.g18509 ⟨a18508, trivial, trivial, trivial⟩

theorem a18510 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0462.g18510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18511 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0462.g18511 ⟨a18510, trivial, a18509, trivial⟩

theorem a18512 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18512 ⟨trivial, a18511, trivial⟩

theorem a18513 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18513 ⟨trivial, trivial, trivial, trivial⟩

theorem a18514 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0462.g18514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18515 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18515 ⟨trivial, a18514, trivial⟩

theorem a18516 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0462.g18516 ⟨trivial, a18515, trivial, trivial, trivial, trivial, a18513, trivial⟩

theorem a18517 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0462.g18517 ⟨a18516, a18512, a18507, a18506, trivial⟩

theorem a18518 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0462.g18518 ⟨trivial, a18517, trivial⟩

theorem a18519 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0462.g18519 ⟨trivial, trivial, trivial, trivial⟩

theorem a18520 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18520 ⟨trivial, trivial, trivial, trivial⟩

theorem a18521 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18521 ⟨trivial, a18520, trivial⟩

theorem a18522 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0463.g18522 ⟨trivial, a18521, trivial, a18519, trivial⟩

theorem a18523 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18524 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 5, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18525 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18525 ⟨trivial, a18524, trivial⟩

theorem a18526 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0463.g18526 ⟨trivial, a18525, trivial, trivial, trivial, trivial⟩

theorem a18527 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18527 ⟨trivial, a18526, trivial⟩

theorem a18528 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0463.g18528 ⟨trivial, a18527, trivial, trivial⟩

theorem a18529 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18529 ⟨trivial, trivial, trivial, trivial⟩

theorem a18530 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18530 ⟨trivial, a18529, trivial⟩

theorem a18531 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0463.g18531 ⟨trivial, a18530, trivial, trivial, trivial, trivial⟩

theorem a18532 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18532 ⟨trivial, a18531, trivial⟩

theorem a18533 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0463.g18533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18534 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0463.g18534 ⟨a18533, a18532, a18528, a18523, trivial, trivial, trivial, a18522, trivial⟩

theorem a18535 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0463.g18535 ⟨a18534, a18518, a18504, a18491, trivial, a18490, trivial⟩

theorem a18536 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0463.g18536 ⟨a18535, a18479, a18445, trivial⟩

theorem a18537 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0463.g18537 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18538 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0463.g18538 ⟨a18537, trivial, trivial, trivial⟩

theorem a18539 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18539 ⟨trivial, trivial, trivial, trivial⟩

theorem a18540 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0463.g18540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18541 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0463.g18541 ⟨a18540, a18539, a18538, trivial⟩

theorem a18542 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18542 ⟨trivial, a18541, trivial⟩

theorem a18543 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0463.g18543 ⟨a18542, a18536, trivial⟩

theorem a18544 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18545 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0463.g18545 ⟨a18544, trivial, trivial⟩

theorem a18546 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18547 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18547 ⟨trivial, a18546, trivial⟩

theorem a18548 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18549 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block0463.g18549 ⟨trivial, trivial, trivial, a18548, trivial, trivial⟩

theorem a18550 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18551 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18552 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0463.g18552 ⟨trivial, trivial, a18551, trivial⟩

theorem a18553 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0463.g18553 ⟨trivial, a18552, trivial⟩

theorem a18554 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0463.g18554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18555 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0463.g18555 ⟨a18554, a18553, a18550, a18549, trivial, trivial, trivial⟩

theorem a18556 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0463.g18556 ⟨a18555, a18547, a18545, trivial⟩

theorem a18557 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0463.g18557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18558 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0463.g18558 ⟨trivial, trivial, a18557, trivial, trivial⟩

theorem a18559 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 0, 5, 6, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0463.g18559 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
