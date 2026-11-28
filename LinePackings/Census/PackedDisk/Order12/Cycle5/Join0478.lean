module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1912
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1913
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1914
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1915
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0473
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0475
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0476
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0477

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76480 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1912.g76480 ⟨trivial, a76479, trivial, a76477, trivial⟩

theorem a76481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1912.g76481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76482 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76482 ⟨trivial, a76481, trivial⟩

theorem a76483 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1912.g76483 ⟨trivial, a76482, trivial, trivial⟩

theorem a76484 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1912.g76484 ⟨a76483, trivial⟩

theorem a76485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1912.g76485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76486 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76486 ⟨trivial, a76485, trivial⟩

theorem a76487 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1912.g76487 ⟨trivial, a76486, trivial, trivial⟩

theorem a76488 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1912.g76488 ⟨a76487, trivial⟩

theorem a76489 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1912.g76489 ⟨trivial, a76488, a76484, trivial, trivial⟩

theorem a76490 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1912.g76490 ⟨trivial, trivial, trivial⟩

theorem a76491 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76491 ⟨trivial, a76490, trivial⟩

theorem a76492 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1912.g76492 ⟨trivial, a76491, trivial, trivial, trivial⟩

theorem a76493 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1912.g76493 ⟨trivial, trivial, trivial⟩

theorem a76494 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1912.g76494 ⟨trivial, trivial, trivial, a76493, trivial⟩

theorem a76495 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76495 ⟨trivial, a76494, trivial⟩

theorem a76496 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1912.g76496 ⟨trivial, a76495, trivial, trivial, a76492, trivial⟩

theorem a76497 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76497 ⟨trivial, a76496, trivial⟩

theorem a76498 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1912.g76498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76499 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1912.g76499 ⟨a76498, trivial⟩

theorem a76500 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1912.g76500 ⟨a76499, trivial, trivial, trivial, trivial, trivial⟩

theorem a76501 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1912.g76501 ⟨a76500, trivial⟩

theorem a76502 : GoodAt (mkPar 12 5) tab12 [7, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1912.g76502 ⟨a76501, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76503 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1912.g76503 ⟨a76502, a76497, trivial, a76489, trivial, trivial, trivial, a76480, trivial⟩

theorem a76504 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1912.g76504 ⟨a76503, a76476, a76427, a76425, trivial, trivial, a76418, trivial⟩

theorem a76505 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1912.g76505 ⟨a76504, a76398, a76236, trivial, trivial, a76231, trivial⟩

theorem a76506 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1912.g76506 ⟨a76505, a76138, a75761, trivial⟩

theorem a76507 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1912.g76507 ⟨trivial, trivial, trivial, trivial⟩

theorem a76508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1912.g76508 ⟨trivial, trivial, trivial, trivial⟩

theorem a76509 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76509 ⟨trivial, a76508, trivial⟩

theorem a76510 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1912.g76510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76511 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1912.g76511 ⟨a76510, a76509, a76507, trivial⟩

theorem a76512 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1912.g76512 ⟨a76511, trivial⟩

theorem a76513 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76513 ⟨trivial, a76512, trivial⟩

theorem a76514 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1912.g76514 ⟨trivial, a76513, trivial, trivial, trivial⟩

theorem a76515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1912.g76515 ⟨a76514, trivial, trivial⟩

theorem a76516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1912.g76516 ⟨a76515, trivial, trivial⟩

theorem a76517 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1912.g76517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76518 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1912.g76518 ⟨a76517, trivial⟩

theorem a76519 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1912.g76519 ⟨trivial, a76518, trivial⟩

theorem a76520 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1913.g76520 ⟨trivial, a76519, trivial, trivial, trivial, trivial⟩

theorem a76521 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1913.g76521 ⟨a76520, trivial, trivial, trivial, trivial⟩

theorem a76522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1913.g76522 ⟨a76521, trivial, trivial, trivial, trivial⟩

theorem a76523 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1913.g76523 ⟨a76522, a76516, trivial⟩

theorem a76524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1913.g76524 ⟨trivial, trivial, trivial⟩

theorem a76525 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1913.g76525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1913.g76526 ⟨a76525, trivial, a76524, trivial⟩

theorem a76527 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1913.g76527 ⟨trivial, trivial, trivial, trivial⟩

theorem a76528 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1913.g76528 ⟨trivial, trivial, trivial, a76527, trivial⟩

theorem a76529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1913.g76529 ⟨trivial, trivial, trivial, trivial⟩

theorem a76530 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76530 ⟨trivial, a76529, trivial⟩

theorem a76531 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1913.g76531 ⟨a76530, trivial⟩

theorem a76532 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76532 ⟨trivial, a76531, trivial⟩

theorem a76533 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1913.g76533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76534 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1913.g76534 ⟨a76533, a76532, trivial, trivial, trivial, a76528, trivial⟩

theorem a76535 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1913.g76535 ⟨a76534, trivial, trivial, a76526, trivial⟩

theorem a76536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1913.g76536 ⟨a76535, a76523, trivial⟩

theorem a76537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1913.g76537 ⟨trivial, trivial, trivial⟩

theorem a76538 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1913.g76538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76539 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1913.g76539 ⟨a76538, a76537, trivial⟩

theorem a76540 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76540 ⟨trivial, a76539, trivial⟩

theorem a76541 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1913.g76541 ⟨a76540, trivial⟩

theorem a76542 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1913.g76542 ⟨trivial, trivial, trivial⟩

theorem a76543 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76543 ⟨trivial, a76542, trivial⟩

theorem a76544 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1913.g76544 ⟨trivial, trivial, trivial⟩

theorem a76545 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76545 ⟨trivial, a76544, trivial⟩

theorem a76546 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76546 ⟨trivial, a76545, trivial⟩

theorem a76547 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76547 ⟨trivial, a76546, trivial⟩

theorem a76548 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1913.g76548 ⟨trivial, a76547, a76543, trivial⟩

theorem a76549 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1913.g76549 ⟨a76548, a76541, a76536, trivial⟩

theorem a76550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1913.g76550 ⟨trivial, trivial, trivial⟩

theorem a76551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1913.g76551 ⟨trivial, a76550, trivial⟩

theorem a76552 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1913.g76552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76553 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1913.g76553 ⟨a76552, a76551, trivial, trivial⟩

theorem a76554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1913.g76554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1913.g76555 ⟨trivial, trivial, trivial, trivial, a76554, trivial⟩

theorem a76556 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1913.g76556 ⟨a76555, a76553, trivial⟩

theorem a76557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1913.g76557 ⟨a76556, trivial⟩

theorem a76558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1913.g76558 ⟨trivial, trivial, trivial⟩

theorem a76559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1913.g76559 ⟨a76558, trivial⟩

theorem a76560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1914.g76560 ⟨a76559, a76557, trivial⟩

theorem a76561 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1914.g76561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76562 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1914.g76562 ⟨a76561, trivial, trivial, trivial⟩

theorem a76563 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76563 ⟨trivial, a76562, trivial⟩

theorem a76564 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1914.g76564 ⟨a76563, trivial⟩

theorem a76565 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1914.g76565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76566 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1914.g76566 ⟨trivial, trivial, trivial, a76565, trivial⟩

theorem a76567 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76567 ⟨trivial, a76566, trivial⟩

theorem a76568 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1914.g76568 ⟨trivial, a76567, trivial, trivial, trivial⟩

theorem a76569 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76569 ⟨trivial, a76568, trivial⟩

theorem a76570 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1914.g76570 ⟨a76569, trivial⟩

theorem a76571 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1914.g76571 ⟨a76570, a76564, trivial, trivial⟩

theorem a76572 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1914.g76572 ⟨a76571, a76560, trivial⟩

theorem a76573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1914.g76573 ⟨a76572, trivial⟩

theorem a76574 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1914.g76574 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76575 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1914.g76575 ⟨a76574, trivial, trivial, trivial⟩

theorem a76576 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76576 ⟨trivial, a76575, trivial⟩

theorem a76577 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1914.g76577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76578 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76578 ⟨trivial, a76577, trivial⟩

theorem a76579 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76579 ⟨trivial, a76578, trivial⟩

theorem a76580 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1914.g76580 ⟨trivial, a76579, trivial, trivial, trivial, trivial, trivial⟩

theorem a76581 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1914.g76581 ⟨a76580, a76576, trivial⟩

theorem a76582 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1914.g76582 ⟨trivial, trivial, trivial, trivial⟩

theorem a76583 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1914.g76583 ⟨trivial, trivial, a76582, trivial⟩

theorem a76584 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76584 ⟨trivial, a76583, trivial⟩

theorem a76585 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1914.g76585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76586 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1914.g76586 ⟨a76585, a76584, trivial, trivial, trivial⟩

theorem a76587 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1914.g76587 ⟨a76586, trivial⟩

theorem a76588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1914.g76588 ⟨trivial, trivial, trivial, trivial⟩

theorem a76589 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76589 ⟨trivial, a76588, trivial⟩

theorem a76590 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1914.g76590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76591 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1914.g76591 ⟨a76590, a76589, trivial, trivial⟩

theorem a76592 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1914.g76592 ⟨a76591, trivial⟩

theorem a76593 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1914.g76593 ⟨trivial, a76592, a76587, trivial⟩

theorem a76594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1914.g76594 ⟨trivial, trivial, trivial, trivial⟩

theorem a76595 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76595 ⟨trivial, a76594, trivial⟩

theorem a76596 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1914.g76596 ⟨trivial, trivial, trivial, trivial⟩

theorem a76597 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1914.g76597 ⟨trivial, a76596, trivial⟩

theorem a76598 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1914.g76598 ⟨trivial, a76597, trivial, trivial, trivial, trivial, trivial⟩

theorem a76599 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1914.g76599 ⟨a76598, a76595, trivial⟩

theorem a76600 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76600 ⟨trivial, a76599, trivial⟩

theorem a76601 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1915.g76601 ⟨trivial, trivial, trivial, trivial⟩

theorem a76602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1915.g76602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1915.g76603 ⟨trivial, trivial, a76602, trivial⟩

theorem a76604 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76604 ⟨trivial, a76603, trivial⟩

theorem a76605 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1915.g76605 ⟨trivial, a76604, trivial, trivial⟩

theorem a76606 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1915.g76606 ⟨a76605, trivial⟩

theorem a76607 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1915.g76607 ⟨trivial, a76606, trivial, trivial, trivial, a76601, trivial⟩

theorem a76608 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1915.g76608 ⟨a76607, a76600, a76593, trivial, a76581, trivial⟩

theorem a76609 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1915.g76609 ⟨a76608, trivial, trivial⟩

theorem a76610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1915.g76610 ⟨a76609, a76573, trivial⟩

theorem a76611 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1915.g76611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76612 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1915.g76612 ⟨trivial, trivial, a76611, trivial⟩

theorem a76613 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1915.g76613 ⟨a76612, trivial⟩

theorem a76614 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1915.g76614 ⟨trivial, a76613, trivial, trivial, trivial, trivial⟩

theorem a76615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1915.g76615 ⟨a76614, trivial, trivial, trivial⟩

theorem a76616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1915.g76616 ⟨a76615, trivial, trivial⟩

theorem a76617 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76617 ⟨trivial, a76616, trivial⟩

theorem a76618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1915.g76618 ⟨trivial, trivial, trivial, trivial⟩

theorem a76619 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1915.g76619 ⟨a76618, trivial⟩

theorem a76620 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1915.g76620 ⟨trivial, a76619, trivial, trivial⟩

theorem a76621 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1915.g76621 ⟨trivial, trivial, a76620, trivial⟩

theorem a76622 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76622 ⟨trivial, a76621, trivial⟩

theorem a76623 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1915.g76623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76624 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76624 ⟨trivial, a76623, trivial⟩

theorem a76625 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76625 ⟨trivial, a76624, trivial⟩

theorem a76626 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1915.g76626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76627 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1915.g76627 ⟨a76626, a76625, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76628 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1915.g76628 ⟨a76627, a76622, trivial, trivial, trivial, trivial⟩

theorem a76629 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1915.g76629 ⟨a76628, a76617, trivial⟩

theorem a76630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1915.g76630 ⟨trivial, trivial, trivial, trivial⟩

theorem a76631 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1915.g76631 ⟨trivial, trivial, trivial⟩

theorem a76632 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1915.g76632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76633 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1915.g76633 ⟨a76632, a76631, trivial⟩

theorem a76634 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1915.g76634 ⟨trivial, a76633, trivial⟩

theorem a76635 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1915.g76635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76636 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1915.g76636 ⟨a76635, a76634, trivial, trivial, a76630, trivial⟩

theorem a76637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1915.g76637 ⟨a76636, a76629, trivial⟩

theorem a76638 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1915.g76638 ⟨trivial, trivial, trivial⟩

theorem a76639 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1915.g76639 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
