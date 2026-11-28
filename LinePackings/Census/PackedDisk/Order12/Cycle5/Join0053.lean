module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0212
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0213
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0214
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0215
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0011
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0023
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0031
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0043
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0046
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0050
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0051
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0052

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a8480 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0212.g8480 ⟨a8479, trivial⟩

theorem a8481 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0212.g8481 ⟨a8480, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a8476, trivial⟩

theorem a8482 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 30 Block0212.g8482 ⟨a8481, a8475, a8449, a8447, trivial, trivial, trivial, trivial, a8442, trivial⟩

theorem a8483 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0212.g8483 ⟨a8482, a8421, a8246, a8222, trivial, trivial, a8216, trivial⟩

theorem a8484 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0212.g8484 ⟨a8483, a8094, a7429, a7392, trivial⟩

theorem a8485 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0212.g8485 ⟨a8484, trivial⟩

theorem a8486 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0212.g8486 ⟨a8485, a7035, trivial, a5118, trivial⟩

theorem a8487 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0212.g8487 ⟨a8486, trivial, a3693, trivial⟩

theorem a8488 : GoodAt (mkPar 12 5) tab12 [1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0212.g8488 ⟨a8487, trivial, trivial⟩

theorem a8489 : GoodAt (mkPar 12 5) tab12 [0, 0] :=
  good_split _ _ 300 _ 2 0 Block0212.g8489 ⟨a8488, a1919, trivial⟩

theorem a8490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0212.g8490 ⟨trivial, trivial, trivial, trivial⟩

theorem a8491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0212.g8491 ⟨a8490, trivial, trivial⟩

theorem a8492 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0212.g8492 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0212.g8493 ⟨a8492, trivial, trivial, trivial⟩

theorem a8494 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8495 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8496 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0212.g8496 ⟨a8495, trivial, trivial, a8494, trivial⟩

theorem a8497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0212.g8497 ⟨a8496, trivial, trivial, a8493, trivial⟩

theorem a8498 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0212.g8498 ⟨a8497, a8491, trivial⟩

theorem a8499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0212.g8499 ⟨trivial, trivial, trivial⟩

theorem a8500 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8500 ⟨trivial, a8499, trivial⟩

theorem a8501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0212.g8501 ⟨a8500, a8498, trivial⟩

theorem a8502 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0212.g8502 ⟨trivial, trivial, trivial⟩

theorem a8503 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0212.g8503 ⟨trivial, trivial, trivial⟩

theorem a8504 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0212.g8504 ⟨trivial, trivial, trivial, trivial⟩

theorem a8505 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0212.g8505 ⟨a8504, a8503, a8502, trivial⟩

theorem a8506 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0212.g8506 ⟨a8505, a8501, trivial⟩

theorem a8507 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0212.g8507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0212.g8508 ⟨a8507, trivial, trivial, trivial⟩

theorem a8509 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0212.g8509 ⟨trivial, trivial, trivial⟩

theorem a8510 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8511 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0212.g8511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8512 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0212.g8512 ⟨a8511, trivial, trivial, trivial, a8510, trivial⟩

theorem a8513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0212.g8513 ⟨a8512, a8509, trivial, a8508, trivial⟩

theorem a8514 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8515 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8515 ⟨trivial, a8514, trivial⟩

theorem a8516 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0212.g8516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8517 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0212.g8517 ⟨a8516, a8515, trivial, trivial, trivial, trivial⟩

theorem a8518 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8519 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8519 ⟨trivial, a8518, trivial⟩

theorem a8520 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8521 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0213.g8521 ⟨trivial, trivial, trivial, trivial, trivial, a8520, trivial⟩

theorem a8522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0213.g8522 ⟨a8521, a8519, trivial, trivial, a8517, trivial⟩

theorem a8523 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0213.g8523 ⟨a8522, a8513, trivial⟩

theorem a8524 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8524 ⟨trivial, trivial, trivial, trivial⟩

theorem a8525 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8525 ⟨trivial, a8524, trivial⟩

theorem a8526 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0213.g8526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0213.g8527 ⟨a8526, a8525, trivial, trivial, trivial, trivial⟩

theorem a8528 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8528 ⟨trivial, trivial, trivial, trivial⟩

theorem a8529 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8529 ⟨trivial, a8528, trivial⟩

theorem a8530 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0213.g8530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8531 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0213.g8531 ⟨a8530, a8529, trivial, trivial, trivial, trivial⟩

theorem a8532 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8532 ⟨trivial, a8531, trivial⟩

theorem a8533 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8534 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8535 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8535 ⟨trivial, a8534, trivial⟩

theorem a8536 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0213.g8536 ⟨trivial, a8535, trivial, trivial, trivial, trivial, a8533, trivial⟩

theorem a8537 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0213.g8537 ⟨a8536, a8532, a8527, trivial⟩

theorem a8538 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8540 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8540 ⟨trivial, a8539, trivial⟩

theorem a8541 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8542 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0213.g8542 ⟨a8541, a8540, a8538, trivial⟩

theorem a8543 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8543 ⟨trivial, a8542, trivial⟩

theorem a8544 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8545 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8546 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8546 ⟨trivial, a8545, trivial⟩

theorem a8547 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0213.g8547 ⟨trivial, a8546, trivial, a8544, trivial⟩

theorem a8548 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8549 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8549 ⟨trivial, a8548, trivial⟩

theorem a8550 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0213.g8550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8551 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0213.g8551 ⟨a8550, a8549, trivial, trivial, trivial, trivial, a8547, trivial⟩

theorem a8552 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0213.g8552 ⟨a8551, a8543, trivial, trivial, trivial, a8537, trivial⟩

theorem a8553 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0213.g8553 ⟨a8552, trivial, a8523, trivial⟩

theorem a8554 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8555 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0213.g8555 ⟨a8554, trivial, trivial, trivial⟩

theorem a8556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0213.g8556 ⟨trivial, trivial, trivial⟩

theorem a8557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8558 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0213.g8558 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8559 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0213.g8559 ⟨a8558, trivial, trivial, trivial, a8557, trivial⟩

theorem a8560 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0214.g8560 ⟨a8559, a8556, a8555, trivial⟩

theorem a8561 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8561 ⟨trivial, a8560, trivial⟩

theorem a8562 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0214.g8562 ⟨trivial, trivial, trivial, trivial⟩

theorem a8563 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0214.g8563 ⟨a8562, a8561, trivial⟩

theorem a8564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8565 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0214.g8565 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8566 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0214.g8566 ⟨trivial, trivial, trivial, trivial, a8565, trivial⟩

theorem a8567 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0214.g8567 ⟨a8566, trivial, a8564, trivial⟩

theorem a8568 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0214.g8568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8569 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0214.g8569 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8570 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8570 ⟨trivial, a8569, trivial⟩

theorem a8571 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0214.g8571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0214.g8572 ⟨a8571, a8570, trivial, a8568, trivial⟩

theorem a8573 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8574 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8574 ⟨trivial, a8573, trivial⟩

theorem a8575 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0214.g8575 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8576 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0214.g8576 ⟨trivial, trivial, trivial, trivial, trivial, a8575, trivial⟩

theorem a8577 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0214.g8577 ⟨a8576, a8574, trivial, trivial, a8572, trivial⟩

theorem a8578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0214.g8578 ⟨a8577, a8567, trivial⟩

theorem a8579 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0214.g8579 ⟨trivial, trivial, trivial⟩

theorem a8580 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8580 ⟨trivial, a8579, trivial⟩

theorem a8581 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0214.g8581 ⟨a8580, a8578, trivial⟩

theorem a8582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8583 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0214.g8583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0214.g8584 ⟨a8583, trivial, trivial, trivial, a8582, trivial⟩

theorem a8585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8586 ⟨trivial, a8585, trivial⟩

theorem a8587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0214.g8587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8588 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0214.g8588 ⟨trivial, trivial, trivial, trivial, trivial, a8587, trivial⟩

theorem a8589 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0214.g8589 ⟨a8588, a8586, a8584, trivial⟩

theorem a8590 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8592 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8592 ⟨trivial, a8591, trivial⟩

theorem a8593 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0214.g8593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0214.g8594 ⟨a8593, a8592, a8590, trivial⟩

theorem a8595 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8595 ⟨trivial, a8594, trivial⟩

theorem a8596 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0214.g8596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8597 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0214.g8597 ⟨trivial, trivial, trivial⟩

theorem a8598 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0214.g8598 ⟨trivial, a8597, trivial, a8596, trivial⟩

theorem a8599 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8599 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8600 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8600 ⟨trivial, a8599, trivial⟩

theorem a8601 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0215.g8601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8602 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0215.g8602 ⟨a8601, a8600, trivial, trivial, trivial, trivial, a8598, trivial⟩

theorem a8603 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0215.g8603 ⟨a8602, a8595, trivial, a8589, trivial⟩

theorem a8604 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0215.g8604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8605 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0215.g8605 ⟨a8604, trivial, trivial, trivial, trivial⟩

theorem a8606 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8606 ⟨trivial, a8605, trivial⟩

theorem a8607 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8607 ⟨trivial, a8606, trivial⟩

theorem a8608 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8610 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8610 ⟨trivial, a8609, trivial⟩

theorem a8611 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0215.g8611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8612 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0215.g8612 ⟨trivial, trivial, trivial, trivial, trivial, a8611, trivial⟩

theorem a8613 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0215.g8613 ⟨a8612, a8610, a8608, trivial⟩

theorem a8614 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8614 ⟨trivial, a8613, trivial⟩

theorem a8615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0215.g8615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8616 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0215.g8616 ⟨trivial, trivial, trivial, a8615, trivial⟩

theorem a8617 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8618 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8618 ⟨trivial, a8617, trivial⟩

theorem a8619 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0215.g8619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8620 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0215.g8620 ⟨a8619, a8618, trivial, trivial, a8616, trivial⟩

theorem a8621 : GoodAt (mkPar 12 5) tab12 [3, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0215.g8621 ⟨trivial, trivial, trivial⟩

theorem a8622 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8623 : GoodAt (mkPar 12 5) tab12 [4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8623 ⟨trivial, a8622, trivial⟩

theorem a8624 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0215.g8624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8625 : GoodAt (mkPar 12 5) tab12 [5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0215.g8625 ⟨trivial, trivial, trivial, trivial, a8624, trivial⟩

theorem a8626 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0215.g8626 ⟨a8625, a8623, a8621, trivial, trivial, a8620, trivial⟩

theorem a8627 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0215.g8627 ⟨a8626, a8614, a8607, trivial, trivial, a8603, trivial⟩

theorem a8628 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0215.g8628 ⟨a8627, a8581, a8563, trivial, trivial, a8553, trivial⟩

theorem a8629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0215.g8629 ⟨a8628, a8506, trivial, trivial⟩

theorem a8630 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0215.g8630 ⟨trivial, trivial, trivial⟩

theorem a8631 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8631 ⟨trivial, a8630, trivial⟩

theorem a8632 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8632 ⟨trivial, a8631, trivial⟩

theorem a8633 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0215.g8633 ⟨trivial, trivial, trivial⟩

theorem a8634 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0215.g8634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8635 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0215.g8635 ⟨a8634, trivial, a8633, trivial⟩

theorem a8636 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0215.g8636 ⟨trivial, trivial, trivial⟩

theorem a8637 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8638 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0215.g8638 ⟨trivial, trivial, trivial, trivial, trivial, a8637, trivial⟩

theorem a8639 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0215.g8639 ⟨a8638, trivial, a8636, trivial, trivial, a8635, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
