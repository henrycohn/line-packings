module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1212
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1213
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1214
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1215
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0302

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48480 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1212.g48480 ⟨a48479, trivial, a48478, trivial⟩

theorem a48481 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48481 ⟨trivial, a48480, trivial⟩

theorem a48482 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48482 ⟨trivial, a48481, trivial⟩

theorem a48483 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1212.g48483 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48484 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48484 ⟨trivial, a48483, trivial⟩

theorem a48485 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48485 ⟨trivial, a48484, trivial⟩

theorem a48486 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1212.g48486 ⟨trivial, trivial, a48485, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1212.g48487 ⟨a48486, a48482, trivial, trivial, trivial, a48477, trivial⟩

theorem a48488 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1212.g48488 ⟨a48487, trivial, trivial⟩

theorem a48489 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1212.g48489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1212.g48490 ⟨a48489, trivial, trivial, trivial⟩

theorem a48491 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1212.g48491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48492 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1212.g48492 ⟨a48491, trivial, trivial, trivial, a48490, trivial⟩

theorem a48493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1212.g48493 ⟨a48492, a48488, trivial⟩

theorem a48494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48494 ⟨trivial, a48493, trivial⟩

theorem a48495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1212.g48495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48496 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1212.g48496 ⟨a48495, trivial, trivial⟩

theorem a48497 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1212.g48497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48498 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1212.g48498 ⟨a48497, a48496, trivial⟩

theorem a48499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1212.g48499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48500 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1212.g48500 ⟨a48499, trivial, trivial⟩

theorem a48501 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1212.g48501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1212.g48502 ⟨a48501, trivial, trivial⟩

theorem a48503 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48503 ⟨trivial, a48502, trivial⟩

theorem a48504 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1212.g48504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48505 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1212.g48505 ⟨a48504, a48503, a48500, trivial⟩

theorem a48506 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48506 ⟨trivial, a48505, trivial⟩

theorem a48507 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1212.g48507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48508 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48508 ⟨trivial, a48507, trivial⟩

theorem a48509 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1212.g48509 ⟨trivial, a48508, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48510 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1212.g48510 ⟨a48509, a48506, trivial, trivial, trivial, a48498, trivial⟩

theorem a48511 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1212.g48511 ⟨a48510, a48494, a48475, trivial⟩

theorem a48512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1212.g48512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48513 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1212.g48513 ⟨a48512, trivial, trivial, trivial⟩

theorem a48514 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48514 ⟨trivial, a48513, trivial⟩

theorem a48515 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48515 ⟨trivial, a48514, trivial⟩

theorem a48516 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1212.g48516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48517 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1212.g48517 ⟨a48516, trivial⟩

theorem a48518 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1212.g48518 ⟨trivial, a48517, trivial⟩

theorem a48519 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1212.g48519 ⟨trivial, trivial, a48518, trivial, trivial, trivial, trivial, trivial⟩

theorem a48520 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1213.g48520 ⟨a48519, a48515, trivial, trivial, trivial⟩

theorem a48521 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1213.g48521 ⟨a48520, trivial, trivial⟩

theorem a48522 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1213.g48522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1213.g48523 ⟨a48522, trivial, trivial, trivial, trivial⟩

theorem a48524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1213.g48524 ⟨a48523, a48521, trivial⟩

theorem a48525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1213.g48525 ⟨trivial, trivial, trivial, trivial⟩

theorem a48526 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1213.g48526 ⟨trivial, trivial, trivial, trivial⟩

theorem a48527 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48527 ⟨trivial, a48526, trivial⟩

theorem a48528 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48528 ⟨trivial, a48527, trivial⟩

theorem a48529 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1213.g48529 ⟨trivial, trivial, trivial⟩

theorem a48530 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1213.g48530 ⟨trivial, trivial, a48529, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48531 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1213.g48531 ⟨a48530, a48528, trivial, trivial, trivial, a48525, trivial⟩

theorem a48532 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1213.g48532 ⟨a48531, trivial, trivial⟩

theorem a48533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1213.g48533 ⟨trivial, trivial, trivial, trivial⟩

theorem a48534 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1213.g48534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48535 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1213.g48535 ⟨a48534, trivial, trivial, trivial, a48533, trivial⟩

theorem a48536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1213.g48536 ⟨a48535, a48532, trivial⟩

theorem a48537 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48537 ⟨trivial, a48536, trivial⟩

theorem a48538 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1213.g48538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48539 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1213.g48539 ⟨a48538, trivial, trivial⟩

theorem a48540 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1213.g48540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1213.g48541 ⟨a48540, trivial, a48539, trivial⟩

theorem a48542 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1213.g48542 ⟨trivial, trivial, trivial, trivial⟩

theorem a48543 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48543 ⟨trivial, a48542, trivial⟩

theorem a48544 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1213.g48544 ⟨trivial, a48543, trivial, trivial⟩

theorem a48545 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48545 ⟨trivial, a48544, trivial⟩

theorem a48546 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48546 ⟨trivial, a48545, trivial⟩

theorem a48547 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48547 ⟨trivial, a48546, trivial⟩

theorem a48548 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1213.g48548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48549 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1213.g48549 ⟨a48548, trivial, trivial⟩

theorem a48550 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1213.g48550 ⟨trivial, trivial, a48549, trivial⟩

theorem a48551 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48551 ⟨trivial, a48550, trivial⟩

theorem a48552 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1213.g48552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48553 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1213.g48553 ⟨trivial, trivial, trivial, trivial⟩

theorem a48554 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48554 ⟨trivial, a48553, trivial⟩

theorem a48555 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48555 ⟨trivial, a48554, trivial⟩

theorem a48556 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1213.g48556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48557 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1213.g48557 ⟨trivial, a48556, trivial⟩

theorem a48558 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1213.g48558 ⟨trivial, a48557, a48555, trivial, trivial, trivial, trivial, a48552, trivial⟩

theorem a48559 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1213.g48559 ⟨a48558, a48551, a48547, trivial, trivial, a48541, trivial⟩

theorem a48560 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1214.g48560 ⟨a48559, a48537, a48524, trivial⟩

theorem a48561 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1214.g48561 ⟨trivial, trivial, trivial, trivial⟩

theorem a48562 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48562 ⟨trivial, a48561, trivial⟩

theorem a48563 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1214.g48563 ⟨a48562, a48560, trivial⟩

theorem a48564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1214.g48564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1214.g48565 ⟨a48564, trivial, trivial⟩

theorem a48566 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48566 ⟨trivial, a48565, trivial⟩

theorem a48567 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1214.g48567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1214.g48568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1214.g48569 ⟨a48568, trivial, trivial⟩

theorem a48570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48570 ⟨trivial, a48569, trivial⟩

theorem a48571 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48571 ⟨trivial, a48570, trivial⟩

theorem a48572 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1214.g48572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48573 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1214.g48573 ⟨a48572, a48571, a48567, a48566, trivial⟩

theorem a48574 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1214.g48574 ⟨trivial, trivial, trivial, trivial⟩

theorem a48575 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1214.g48575 ⟨trivial, trivial, a48574, trivial⟩

theorem a48576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1214.g48576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48577 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1214.g48577 ⟨a48576, trivial, trivial⟩

theorem a48578 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1214.g48578 ⟨trivial, trivial, a48577, trivial⟩

theorem a48579 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1214.g48579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48580 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1214.g48580 ⟨a48579, trivial, trivial⟩

theorem a48581 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1214.g48581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48582 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1214.g48582 ⟨a48581, trivial, a48580, trivial⟩

theorem a48583 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48583 ⟨trivial, a48582, trivial⟩

theorem a48584 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1214.g48584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48585 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48585 ⟨trivial, a48584, trivial⟩

theorem a48586 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1214.g48586 ⟨trivial, a48585, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48587 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1214.g48587 ⟨a48586, a48583, trivial, a48578, trivial⟩

theorem a48588 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48588 ⟨trivial, a48587, trivial⟩

theorem a48589 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1214.g48589 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48590 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1214.g48590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48591 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48591 ⟨trivial, a48590, trivial⟩

theorem a48592 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1214.g48592 ⟨trivial, a48591, trivial, trivial, trivial, trivial, trivial, a48589, trivial⟩

theorem a48593 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1214.g48593 ⟨a48592, a48588, a48575, trivial, trivial, a48573, trivial⟩

theorem a48594 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1214.g48594 ⟨a48593, a48563, a48511, trivial⟩

theorem a48595 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1214.g48595 ⟨trivial, trivial, trivial, trivial⟩

theorem a48596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1214.g48596 ⟨trivial, trivial, trivial, trivial⟩

theorem a48597 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48597 ⟨trivial, a48596, trivial⟩

theorem a48598 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1214.g48598 ⟨trivial, a48597, a48595, trivial⟩

theorem a48599 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1214.g48599 ⟨trivial, a48598, trivial⟩

theorem a48600 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1215.g48600 ⟨a48599, a48594, trivial⟩

theorem a48601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1215.g48601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1215.g48602 ⟨a48601, trivial, trivial⟩

theorem a48603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48603 ⟨trivial, a48602, trivial⟩

theorem a48604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48604 ⟨trivial, a48603, trivial⟩

theorem a48605 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1215.g48605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48606 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1215.g48606 ⟨a48605, a48604, trivial, trivial⟩

theorem a48607 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1215.g48607 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48608 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1215.g48608 ⟨a48607, trivial, trivial⟩

theorem a48609 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48609 ⟨trivial, a48608, trivial⟩

theorem a48610 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1215.g48610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48611 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1215.g48611 ⟨a48610, trivial, trivial⟩

theorem a48612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48612 ⟨trivial, a48611, trivial⟩

theorem a48613 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48613 ⟨trivial, a48612, trivial⟩

theorem a48614 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1215.g48614 ⟨trivial, trivial, trivial, trivial⟩

theorem a48615 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1215.g48615 ⟨trivial, trivial, a48614, trivial, trivial, trivial, trivial⟩

theorem a48616 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1215.g48616 ⟨a48615, a48613, a48609, trivial⟩

theorem a48617 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48617 ⟨trivial, a48616, trivial⟩

theorem a48618 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1215.g48618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48619 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48619 ⟨trivial, a48618, trivial⟩

theorem a48620 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1215.g48620 ⟨trivial, a48619, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48621 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1215.g48621 ⟨a48620, a48617, trivial, a48606, trivial⟩

theorem a48622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1215.g48622 ⟨trivial, trivial, trivial, trivial⟩

theorem a48623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48623 ⟨trivial, a48622, trivial⟩

theorem a48624 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1215.g48624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1215.g48625 ⟨a48624, a48623, trivial, trivial⟩

theorem a48626 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48626 ⟨trivial, a48625, trivial⟩

theorem a48627 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1215.g48627 ⟨a48626, trivial⟩

theorem a48628 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1215.g48628 ⟨trivial, trivial, trivial, trivial⟩

theorem a48629 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48629 ⟨trivial, a48628, trivial⟩

theorem a48630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1215.g48630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48631 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1215.g48631 ⟨a48630, a48629, trivial, trivial⟩

theorem a48632 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1215.g48632 ⟨a48631, trivial⟩

theorem a48633 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1215.g48633 ⟨a48632, trivial⟩

theorem a48634 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1215.g48634 ⟨trivial, a48633, a48627, trivial⟩

theorem a48635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1215.g48635 ⟨trivial, trivial, trivial⟩

theorem a48636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48636 ⟨trivial, a48635, trivial⟩

theorem a48637 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1215.g48637 ⟨trivial, a48636, trivial, trivial⟩

theorem a48638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1215.g48638 ⟨trivial, trivial, trivial, trivial⟩

theorem a48639 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1215.g48639 ⟨trivial, a48638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
