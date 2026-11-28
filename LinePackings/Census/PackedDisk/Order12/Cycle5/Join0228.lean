module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0912
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0913
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0914
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0915
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0227

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a36480 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0912.g36480 ⟨trivial, trivial, trivial⟩

theorem a36481 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36481 ⟨trivial, a36480, trivial⟩

theorem a36482 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0912.g36482 ⟨trivial, trivial, trivial⟩

theorem a36483 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0912.g36483 ⟨trivial, trivial, trivial⟩

theorem a36484 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0912.g36484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36485 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0912.g36485 ⟨a36484, a36483, trivial, a36482, trivial⟩

theorem a36486 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0912.g36486 ⟨trivial, trivial, trivial⟩

theorem a36487 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0912.g36487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36488 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36488 ⟨trivial, a36487, trivial⟩

theorem a36489 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0912.g36489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36490 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0912.g36490 ⟨trivial, trivial, trivial, trivial, trivial, a36489, trivial⟩

theorem a36491 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0912.g36491 ⟨a36490, a36488, a36486, trivial, trivial, a36485, trivial⟩

theorem a36492 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0912.g36492 ⟨a36491, a36481, a36479, trivial⟩

theorem a36493 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0912.g36493 ⟨trivial, trivial, trivial, trivial⟩

theorem a36494 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36494 ⟨trivial, a36493, trivial⟩

theorem a36495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0912.g36495 ⟨a36494, a36492, trivial⟩

theorem a36496 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0912.g36496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36497 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0912.g36497 ⟨a36496, trivial, trivial, trivial⟩

theorem a36498 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0912.g36498 ⟨trivial, trivial, trivial, trivial⟩

theorem a36499 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0912.g36499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36500 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0912.g36500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36501 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36501 ⟨trivial, a36500, trivial⟩

theorem a36502 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0912.g36502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36503 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0912.g36503 ⟨a36502, a36501, trivial, trivial, trivial, trivial, a36499, trivial⟩

theorem a36504 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0912.g36504 ⟨a36503, a36498, a36497, trivial⟩

theorem a36505 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0912.g36505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36506 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0912.g36506 ⟨a36505, trivial, trivial, trivial, trivial⟩

theorem a36507 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0912.g36507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36508 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0912.g36508 ⟨a36507, trivial, trivial, trivial, trivial⟩

theorem a36509 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36509 ⟨trivial, a36508, trivial⟩

theorem a36510 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0912.g36510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36511 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0912.g36511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a36510, trivial⟩

theorem a36512 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0912.g36512 ⟨a36511, a36509, trivial, a36506, trivial⟩

theorem a36513 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36513 ⟨trivial, a36512, trivial⟩

theorem a36514 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0912.g36514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0912.g36515 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36516 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36516 ⟨trivial, a36515, trivial⟩

theorem a36517 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0912.g36517 ⟨trivial, a36516, trivial, a36514, trivial⟩

theorem a36518 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0912.g36518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36519 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0912.g36519 ⟨trivial, a36518, trivial⟩

theorem a36520 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0913.g36520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36521 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0913.g36521 ⟨a36520, a36519, trivial, trivial, trivial, trivial, a36517, trivial⟩

theorem a36522 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0913.g36522 ⟨a36521, a36513, trivial, trivial, trivial, a36504, trivial⟩

theorem a36523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0913.g36523 ⟨a36522, a36495, trivial, trivial⟩

theorem a36524 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0913.g36524 ⟨trivial, trivial, trivial, trivial⟩

theorem a36525 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36525 ⟨trivial, a36524, trivial⟩

theorem a36526 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0913.g36526 ⟨trivial, a36525, trivial, trivial⟩

theorem a36527 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0913.g36527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36528 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0913.g36528 ⟨a36527, trivial, trivial, trivial⟩

theorem a36529 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0913.g36529 ⟨trivial, trivial, trivial⟩

theorem a36530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0913.g36530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36531 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0913.g36531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a36530, trivial⟩

theorem a36532 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0913.g36532 ⟨a36531, a36529, a36528, trivial⟩

theorem a36533 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36533 ⟨trivial, a36532, trivial⟩

theorem a36534 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0913.g36534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36535 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0913.g36535 ⟨a36534, trivial, trivial, trivial, trivial⟩

theorem a36536 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0913.g36536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36537 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36537 ⟨trivial, a36536, trivial⟩

theorem a36538 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0913.g36538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36539 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0913.g36539 ⟨a36538, a36537, trivial, trivial, trivial, trivial, trivial, a36535, trivial⟩

theorem a36540 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0913.g36540 ⟨a36539, a36533, a36526, trivial, trivial⟩

theorem a36541 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0913.g36541 ⟨trivial, trivial, trivial, trivial⟩

theorem a36542 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0913.g36542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36543 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0913.g36543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a36542, trivial⟩

theorem a36544 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0913.g36544 ⟨a36543, trivial, trivial, a36541, trivial⟩

theorem a36545 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36545 ⟨trivial, a36544, trivial⟩

theorem a36546 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0913.g36546 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36547 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0913.g36547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36548 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36548 ⟨trivial, a36547, trivial⟩

theorem a36549 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0913.g36549 ⟨trivial, a36548, trivial, trivial, trivial, trivial, a36546, trivial⟩

theorem a36550 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0913.g36550 ⟨a36549, a36545, trivial, trivial, trivial⟩

theorem a36551 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36551 ⟨trivial, a36550, trivial⟩

theorem a36552 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0913.g36552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36553 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36553 ⟨trivial, a36552, trivial⟩

theorem a36554 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0913.g36554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36555 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0913.g36555 ⟨a36554, a36553, trivial, trivial, trivial, trivial⟩

theorem a36556 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0913.g36556 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36557 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36557 ⟨trivial, a36556, trivial⟩

theorem a36558 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0913.g36558 ⟨trivial, a36557, trivial, trivial, trivial, trivial⟩

theorem a36559 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0913.g36559 ⟨trivial, a36558, trivial⟩

theorem a36560 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0914.g36560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36561 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0914.g36561 ⟨a36560, a36559, trivial, trivial, trivial, trivial, a36555, trivial⟩

theorem a36562 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0914.g36562 ⟨a36561, a36551, trivial, trivial, a36540, trivial⟩

theorem a36563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0914.g36563 ⟨a36562, a36523, trivial⟩

theorem a36564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0914.g36564 ⟨a36563, trivial⟩

theorem a36565 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0914.g36565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36566 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0914.g36566 ⟨a36565, trivial, trivial, trivial, trivial⟩

theorem a36567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0914.g36567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36568 ⟨trivial, a36567, trivial⟩

theorem a36569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36569 ⟨trivial, a36568, trivial⟩

theorem a36570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0914.g36570 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36571 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0914.g36571 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36572 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36572 ⟨trivial, a36571, trivial⟩

theorem a36573 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0914.g36573 ⟨trivial, a36572, trivial, trivial, trivial, trivial, a36570, trivial⟩

theorem a36574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0914.g36574 ⟨a36573, a36569, a36566, trivial⟩

theorem a36575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36575 ⟨trivial, a36574, trivial⟩

theorem a36576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0914.g36576 ⟨trivial, trivial, trivial, trivial⟩

theorem a36577 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0914.g36577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36578 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36578 ⟨trivial, a36577, trivial⟩

theorem a36579 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0914.g36579 ⟨trivial, a36578, trivial, trivial, trivial, a36576, trivial⟩

theorem a36580 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0914.g36580 ⟨a36579, a36575, trivial, trivial⟩

theorem a36581 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0914.g36581 ⟨trivial, trivial, trivial, trivial⟩

theorem a36582 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36582 ⟨trivial, a36581, trivial⟩

theorem a36583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0914.g36583 ⟨trivial, a36582, trivial, trivial, trivial⟩

theorem a36584 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0914.g36584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36585 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36585 ⟨trivial, a36584, trivial⟩

theorem a36586 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0914.g36586 ⟨trivial, a36585, trivial, trivial, trivial⟩

theorem a36587 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0914.g36587 ⟨trivial, a36586, trivial⟩

theorem a36588 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0914.g36588 ⟨trivial, a36587, trivial, trivial, a36583, trivial⟩

theorem a36589 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0914.g36589 ⟨a36588, a36580, trivial⟩

theorem a36590 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0914.g36590 ⟨a36589, trivial⟩

theorem a36591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0914.g36591 ⟨a36590, a36564, trivial, trivial⟩

theorem a36592 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0914.g36592 ⟨a36591, trivial⟩

theorem a36593 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0914.g36593 ⟨a36592, trivial⟩

theorem a36594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0914.g36594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36595 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0914.g36595 ⟨a36594, trivial, trivial⟩

theorem a36596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0914.g36596 ⟨trivial, trivial, a36595, trivial⟩

theorem a36597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0914.g36597 ⟨trivial, trivial, trivial⟩

theorem a36598 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0914.g36598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0914.g36599 ⟨a36598, a36597, trivial⟩

theorem a36600 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36600 ⟨trivial, a36599, trivial⟩

theorem a36601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0915.g36601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36602 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0915.g36602 ⟨a36601, a36600, trivial, trivial⟩

theorem a36603 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36603 ⟨trivial, a36602, trivial⟩

theorem a36604 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36604 ⟨trivial, a36603, trivial⟩

theorem a36605 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0915.g36605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36606 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0915.g36606 ⟨trivial, trivial, a36605, trivial⟩

theorem a36607 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36607 ⟨trivial, a36606, trivial⟩

theorem a36608 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0915.g36608 ⟨trivial, a36607, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0915.g36609 ⟨a36608, a36604, trivial, trivial, a36596, trivial⟩

theorem a36610 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0915.g36610 ⟨a36609, trivial, trivial⟩

theorem a36611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0915.g36611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36612 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0915.g36612 ⟨a36611, trivial, trivial⟩

theorem a36613 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0915.g36613 ⟨trivial, trivial, trivial, trivial⟩

theorem a36614 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0915.g36614 ⟨trivial, trivial, trivial, trivial, trivial, a36613, trivial⟩

theorem a36615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0915.g36615 ⟨a36614, a36612, trivial⟩

theorem a36616 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0915.g36616 ⟨trivial, trivial, trivial, trivial⟩

theorem a36617 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36617 ⟨trivial, a36616, trivial⟩

theorem a36618 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36618 ⟨trivial, a36617, trivial⟩

theorem a36619 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0915.g36619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36620 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0915.g36620 ⟨a36619, trivial, trivial⟩

theorem a36621 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36621 ⟨trivial, a36620, trivial⟩

theorem a36622 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0915.g36622 ⟨trivial, trivial, trivial, trivial⟩

theorem a36623 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0915.g36623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a36622, trivial⟩

theorem a36624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0915.g36624 ⟨a36623, a36621, a36618, trivial, trivial, a36615, trivial⟩

theorem a36625 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0915.g36625 ⟨a36624, trivial, trivial⟩

theorem a36626 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0915.g36626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36627 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0915.g36627 ⟨a36626, trivial, trivial⟩

theorem a36628 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36628 ⟨trivial, a36627, trivial⟩

theorem a36629 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0915.g36629 ⟨trivial, trivial, trivial, trivial⟩

theorem a36630 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36630 ⟨trivial, a36629, trivial⟩

theorem a36631 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0915.g36631 ⟨trivial, a36630, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0915.g36632 ⟨a36631, a36628, trivial, trivial⟩

theorem a36633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0915.g36633 ⟨trivial, trivial, trivial⟩

theorem a36634 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36634 ⟨trivial, a36633, trivial⟩

theorem a36635 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0915.g36635 ⟨trivial, a36634, trivial, trivial⟩

theorem a36636 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0915.g36636 ⟨trivial, a36635, trivial⟩

theorem a36637 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0915.g36637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36638 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0915.g36638 ⟨a36637, a36636, trivial, trivial, a36632, trivial⟩

theorem a36639 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0915.g36639 ⟨a36638, a36625, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
