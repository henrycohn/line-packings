module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0212
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0213
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0214
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0215
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0052

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a8480 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0212.g8480 ⟨a8479, a8478, trivial, trivial, a8476, trivial, trivial, a8475, trivial⟩

theorem a8481 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0212.g8481 ⟨a8480, trivial, trivial, trivial⟩

theorem a8482 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8483 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0212.g8483 ⟨trivial, trivial, a8482, trivial⟩

theorem a8484 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8485 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0212.g8485 ⟨trivial, trivial, trivial⟩

theorem a8486 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0212.g8486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8487 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0212.g8487 ⟨a8486, a8485, trivial, trivial, trivial⟩

theorem a8488 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8488 ⟨trivial, a8487, trivial⟩

theorem a8489 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0212.g8489 ⟨trivial, a8488, trivial, a8484, trivial⟩

theorem a8490 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0212.g8490 ⟨trivial, trivial, trivial, trivial⟩

theorem a8491 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8491 ⟨trivial, a8490, trivial⟩

theorem a8492 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0212.g8492 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8493 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0212.g8493 ⟨a8492, a8491, trivial, a8489, trivial⟩

theorem a8494 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0212.g8494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8495 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0212.g8495 ⟨a8494, trivial, trivial, trivial, trivial⟩

theorem a8496 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0212.g8496 ⟨trivial, trivial, trivial, trivial⟩

theorem a8497 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8497 ⟨trivial, a8496, trivial⟩

theorem a8498 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0212.g8498 ⟨trivial, trivial, trivial, trivial⟩

theorem a8499 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0212.g8499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8498, trivial⟩

theorem a8500 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0212.g8500 ⟨a8499, a8497, trivial, trivial, trivial⟩

theorem a8501 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8501 ⟨trivial, a8500, trivial⟩

theorem a8502 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0212.g8502 ⟨trivial, a8501, trivial, a8495, trivial⟩

theorem a8503 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0212.g8503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8504 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0212.g8504 ⟨a8503, trivial, trivial, trivial⟩

theorem a8505 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0212.g8505 ⟨trivial, trivial, a8504, trivial⟩

theorem a8506 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0212.g8506 ⟨trivial, trivial, trivial⟩

theorem a8507 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0212.g8507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8508 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0212.g8508 ⟨a8507, a8506, a8505, trivial⟩

theorem a8509 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8509 ⟨trivial, a8508, trivial⟩

theorem a8510 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8511 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0212.g8511 ⟨trivial, trivial, a8510, trivial⟩

theorem a8512 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0212.g8512 ⟨trivial, trivial, trivial, trivial⟩

theorem a8513 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0212.g8513 ⟨trivial, a8512, a8511, trivial⟩

theorem a8514 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0212.g8514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8515 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8515 ⟨trivial, a8514, trivial⟩

theorem a8516 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0212.g8516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8517 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0212.g8517 ⟨a8516, a8515, trivial, trivial, trivial, trivial, trivial, a8513, trivial⟩

theorem a8518 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0212.g8518 ⟨a8517, a8509, trivial, trivial, trivial⟩

theorem a8519 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0212.g8519 ⟨trivial, a8518, trivial⟩

theorem a8520 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8520 ⟨trivial, trivial, trivial, trivial⟩

theorem a8521 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8521 ⟨trivial, a8520, trivial⟩

theorem a8522 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0213.g8522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8523 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0213.g8523 ⟨a8522, a8521, trivial, trivial, trivial⟩

theorem a8524 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8525 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0213.g8525 ⟨trivial, trivial, trivial, a8524, trivial⟩

theorem a8526 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0213.g8526 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8527 : GoodAt (mkPar 11 4) tab11 [2, 5, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8527 ⟨trivial, a8526, trivial⟩

theorem a8528 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0213.g8528 ⟨trivial, a8527, trivial, trivial, trivial⟩

theorem a8529 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8529 ⟨trivial, trivial, trivial, trivial⟩

theorem a8530 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0213.g8530 ⟨trivial, trivial, a8529, trivial⟩

theorem a8531 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8531 ⟨trivial, a8530, trivial⟩

theorem a8532 : GoodAt (mkPar 11 4) tab11 [4, 0, 7, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0213.g8532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8533 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0213.g8533 ⟨a8532, a8531, trivial, trivial, trivial, trivial⟩

theorem a8534 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8534 ⟨trivial, a8533, trivial⟩

theorem a8535 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0213.g8535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8536 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0213.g8536 ⟨a8535, a8534, trivial, a8528, a8525, trivial, trivial, trivial, a8523, trivial⟩

theorem a8537 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0213.g8537 ⟨a8536, a8519, a8502, a8493, a8483, trivial, a8481, trivial⟩

theorem a8538 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0213.g8538 ⟨a8537, a8471, trivial, trivial⟩

theorem a8539 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8539 ⟨trivial, trivial, trivial, trivial⟩

theorem a8540 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8540 ⟨trivial, a8539, trivial⟩

theorem a8541 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0213.g8541 ⟨a8540, trivial⟩

theorem a8542 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8542 ⟨trivial, trivial, trivial, trivial⟩

theorem a8543 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8543 ⟨trivial, a8542, trivial⟩

theorem a8544 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0213.g8544 ⟨trivial, a8543, trivial, trivial⟩

theorem a8545 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0213.g8545 ⟨a8544, a8541, trivial⟩

theorem a8546 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0213.g8546 ⟨trivial, trivial, trivial, trivial⟩

theorem a8547 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0213.g8547 ⟨a8546, trivial, trivial⟩

theorem a8548 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8548 ⟨trivial, a8547, trivial⟩

theorem a8549 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8550 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0213.g8550 ⟨a8549, trivial, trivial⟩

theorem a8551 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8552 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0213.g8552 ⟨a8551, trivial, trivial⟩

theorem a8553 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8553 ⟨trivial, a8552, trivial⟩

theorem a8554 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8554 ⟨trivial, a8553, trivial⟩

theorem a8555 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8556 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0213.g8556 ⟨a8555, trivial, trivial⟩

theorem a8557 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0213.g8557 ⟨trivial, a8556, trivial⟩

theorem a8558 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0213.g8558 ⟨trivial, a8557, a8554, a8550, trivial⟩

theorem a8559 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0213.g8559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8560 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8560 ⟨trivial, a8559, trivial⟩

theorem a8561 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0214.g8561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8562 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0214.g8562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8561, trivial⟩

theorem a8563 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0214.g8563 ⟨a8562, a8560, trivial, trivial⟩

theorem a8564 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8564 ⟨trivial, a8563, trivial⟩

theorem a8565 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0214.g8565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8566 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0214.g8566 ⟨a8565, trivial, trivial, trivial, trivial, trivial⟩

theorem a8567 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8568 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8568 ⟨trivial, a8567, trivial⟩

theorem a8569 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8569 ⟨trivial, a8568, trivial⟩

theorem a8570 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8570 ⟨trivial, a8569, trivial⟩

theorem a8571 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0214.g8571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8572 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8572 ⟨trivial, a8571, trivial⟩

theorem a8573 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8573 ⟨trivial, a8572, trivial⟩

theorem a8574 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0214.g8574 ⟨trivial, trivial, trivial, trivial, trivial, a8573, trivial⟩

theorem a8575 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0214.g8575 ⟨a8574, a8570, a8566, trivial⟩

theorem a8576 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0214.g8576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8577 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0214.g8577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8578 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8578 ⟨trivial, a8577, trivial⟩

theorem a8579 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0214.g8579 ⟨trivial, a8578, trivial, trivial, a8576, trivial⟩

theorem a8580 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8580 ⟨trivial, a8579, trivial⟩

theorem a8581 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0214.g8581 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8582 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0214.g8582 ⟨trivial, trivial, a8581, trivial⟩

theorem a8583 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8583 ⟨trivial, a8582, trivial⟩

theorem a8584 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0214.g8584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8585 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0214.g8585 ⟨a8584, a8583, trivial, trivial, trivial, a8580, trivial⟩

theorem a8586 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0214.g8586 ⟨a8585, a8575, a8564, trivial⟩

theorem a8587 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8588 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8588 ⟨trivial, a8587, trivial⟩

theorem a8589 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8590 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8591 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8591 ⟨trivial, a8590, trivial⟩

theorem a8592 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8592 ⟨trivial, a8591, trivial⟩

theorem a8593 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0214.g8593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8594 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8594 ⟨trivial, a8593, trivial⟩

theorem a8595 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0214.g8595 ⟨trivial, a8594, a8592, a8589, trivial⟩

theorem a8596 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0214.g8596 ⟨trivial, trivial, trivial, trivial⟩

theorem a8597 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8597 ⟨trivial, a8596, trivial⟩

theorem a8598 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0214.g8598 ⟨trivial, a8597, trivial⟩

theorem a8599 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0214.g8599 ⟨trivial, trivial, trivial, trivial⟩

theorem a8600 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8600 ⟨trivial, a8599, trivial⟩

theorem a8601 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0215.g8601 ⟨trivial, trivial, trivial, trivial⟩

theorem a8602 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0215.g8602 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8603 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8603 ⟨trivial, a8602, trivial⟩

theorem a8604 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0215.g8604 ⟨trivial, trivial, trivial, trivial, trivial, a8603, trivial⟩

theorem a8605 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0215.g8605 ⟨a8604, a8601, a8600, trivial⟩

theorem a8606 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8606 ⟨trivial, a8605, trivial⟩

theorem a8607 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8607 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8608 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8608 ⟨trivial, a8607, trivial⟩

theorem a8609 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8610 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0215.g8610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8611 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8611 ⟨trivial, a8610, trivial⟩

theorem a8612 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8612 ⟨trivial, a8611, trivial⟩

theorem a8613 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0215.g8613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8614 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0215.g8614 ⟨a8613, a8612, a8609, a8608, trivial⟩

theorem a8615 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8616 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8617 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8617 ⟨trivial, a8616, trivial⟩

theorem a8618 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8619 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0215.g8619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a8618, trivial⟩

theorem a8620 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0215.g8620 ⟨a8619, a8617, trivial, a8615, trivial, trivial, trivial, a8614, trivial⟩

theorem a8621 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0215.g8621 ⟨a8620, a8606, a8598, a8595, a8588, trivial, a8586, trivial⟩

theorem a8622 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0215.g8622 ⟨a8621, a8558, trivial, trivial⟩

theorem a8623 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0215.g8623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8624 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0215.g8624 ⟨a8623, trivial, trivial, trivial⟩

theorem a8625 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8625 ⟨trivial, a8624, trivial⟩

theorem a8626 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0215.g8626 ⟨a8625, a8622, trivial⟩

theorem a8627 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0215.g8627 ⟨trivial, trivial, trivial, trivial⟩

theorem a8628 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0215.g8628 ⟨trivial, a8627, trivial, trivial⟩

theorem a8629 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0215.g8629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8630 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8631 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8631 ⟨trivial, a8630, trivial⟩

theorem a8632 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0215.g8632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8633 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0215.g8633 ⟨a8632, a8631, trivial, trivial, a8629, trivial, trivial, a8628, trivial⟩

theorem a8634 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0215.g8634 ⟨a8633, trivial, trivial, trivial⟩

theorem a8635 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0215.g8635 ⟨trivial, trivial, trivial, trivial⟩

theorem a8636 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0215.g8636 ⟨trivial, a8635, trivial⟩

theorem a8637 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0215.g8637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8638 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0215.g8638 ⟨trivial, trivial, a8637, trivial⟩

theorem a8639 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 3, 0, 3, 2, 0, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0215.g8639 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
