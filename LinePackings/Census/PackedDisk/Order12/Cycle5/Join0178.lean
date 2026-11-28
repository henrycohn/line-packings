module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0712
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0713
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0714
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0715
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0177

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a28480 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0712.g28480 ⟨trivial, a28479, trivial, trivial, trivial⟩

theorem a28481 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28481 ⟨trivial, a28480, trivial⟩

theorem a28482 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28482 ⟨trivial, a28481, trivial⟩

theorem a28483 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0712.g28483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28484 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0712.g28484 ⟨a28483, a28482, a28476, trivial, trivial, trivial, a28475, trivial⟩

theorem a28485 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0712.g28485 ⟨a28484, trivial, trivial⟩

theorem a28486 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0712.g28486 ⟨trivial, trivial, trivial, trivial⟩

theorem a28487 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0712.g28487 ⟨trivial, trivial, a28486, trivial⟩

theorem a28488 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28488 ⟨trivial, a28487, trivial⟩

theorem a28489 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0712.g28489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28490 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0712.g28490 ⟨a28489, a28488, trivial, trivial, trivial⟩

theorem a28491 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0712.g28491 ⟨a28490, trivial⟩

theorem a28492 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0712.g28492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28493 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0712.g28493 ⟨a28492, trivial, trivial, trivial⟩

theorem a28494 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28494 ⟨trivial, a28493, trivial⟩

theorem a28495 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0712.g28495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28496 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0712.g28496 ⟨a28495, a28494, trivial, trivial, trivial⟩

theorem a28497 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0712.g28497 ⟨a28496, trivial⟩

theorem a28498 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0712.g28498 ⟨trivial, a28497, a28491, trivial⟩

theorem a28499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0712.g28499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28500 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0712.g28500 ⟨a28499, trivial, trivial⟩

theorem a28501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28501 ⟨trivial, a28500, trivial⟩

theorem a28502 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28502 ⟨trivial, a28501, trivial⟩

theorem a28503 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0712.g28503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28504 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0712.g28504 ⟨a28503, a28502, trivial, trivial⟩

theorem a28505 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0712.g28505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28506 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0712.g28506 ⟨a28505, trivial⟩

theorem a28507 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0712.g28507 ⟨a28506, trivial, a28504, trivial⟩

theorem a28508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0712.g28508 ⟨trivial, trivial, trivial, trivial⟩

theorem a28509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0712.g28509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28510 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0712.g28510 ⟨trivial, trivial, trivial, trivial, trivial, a28509, trivial⟩

theorem a28511 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0712.g28511 ⟨trivial, trivial, a28510, trivial⟩

theorem a28512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0712.g28512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a28511, trivial⟩

theorem a28513 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0712.g28513 ⟨a28512, a28508, trivial, trivial⟩

theorem a28514 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0712.g28514 ⟨trivial, trivial, trivial, trivial⟩

theorem a28515 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28515 ⟨trivial, a28514, trivial⟩

theorem a28516 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0712.g28516 ⟨trivial, a28515, trivial, trivial, trivial⟩

theorem a28517 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0712.g28517 ⟨trivial, trivial, trivial, trivial, trivial, a28516, trivial⟩

theorem a28518 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0712.g28518 ⟨a28517, a28513, trivial⟩

theorem a28519 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0712.g28519 ⟨trivial, a28518, trivial⟩

theorem a28520 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0713.g28520 ⟨trivial, trivial, trivial, trivial⟩

theorem a28521 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0713.g28521 ⟨trivial, trivial, a28520, trivial⟩

theorem a28522 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0713.g28522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28523 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0713.g28523 ⟨trivial, trivial, trivial, trivial⟩

theorem a28524 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0713.g28524 ⟨trivial, trivial, trivial, trivial⟩

theorem a28525 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28525 ⟨trivial, a28524, trivial⟩

theorem a28526 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0713.g28526 ⟨trivial, a28525, trivial, trivial, trivial⟩

theorem a28527 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0713.g28527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28528 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28528 ⟨trivial, a28527, trivial⟩

theorem a28529 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0713.g28529 ⟨trivial, a28528, a28526, trivial⟩

theorem a28530 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28530 ⟨trivial, a28529, trivial⟩

theorem a28531 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0713.g28531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28532 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0713.g28532 ⟨a28531, a28530, a28523, a28522, trivial, trivial, trivial, a28521, trivial⟩

theorem a28533 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0713.g28533 ⟨a28532, a28519, trivial, trivial⟩

theorem a28534 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28534 ⟨trivial, a28533, trivial⟩

theorem a28535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0713.g28535 ⟨trivial, trivial, trivial, trivial⟩

theorem a28536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28536 ⟨trivial, a28535, trivial⟩

theorem a28537 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28537 ⟨trivial, a28536, trivial⟩

theorem a28538 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0713.g28538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28539 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0713.g28539 ⟨a28538, a28537, trivial, trivial⟩

theorem a28540 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0713.g28540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0713.g28541 ⟨trivial, trivial, a28540, trivial⟩

theorem a28542 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28542 ⟨trivial, a28541, trivial⟩

theorem a28543 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0713.g28543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28544 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0713.g28544 ⟨a28543, a28542, trivial, trivial, trivial⟩

theorem a28545 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0713.g28545 ⟨a28544, trivial⟩

theorem a28546 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0713.g28546 ⟨trivial, a28545, trivial, trivial, trivial, a28539, trivial⟩

theorem a28547 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0713.g28547 ⟨a28546, a28534, a28507, a28498, trivial, a28485, trivial⟩

theorem a28548 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0713.g28548 ⟨a28547, a28473, a28362, trivial, trivial⟩

theorem a28549 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0713.g28549 ⟨a28548, trivial, trivial⟩

theorem a28550 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0713.g28550 ⟨trivial, trivial, trivial, trivial⟩

theorem a28551 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0713.g28551 ⟨trivial, trivial, a28550, trivial⟩

theorem a28552 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0713.g28552 ⟨trivial, trivial, trivial⟩

theorem a28553 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0713.g28553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28554 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0713.g28554 ⟨a28553, trivial, a28552, trivial, trivial, trivial, a28551, trivial⟩

theorem a28555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0713.g28555 ⟨a28554, trivial, trivial, trivial⟩

theorem a28556 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0713.g28556 ⟨trivial, trivial, trivial, trivial⟩

theorem a28557 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28557 ⟨trivial, a28556, trivial⟩

theorem a28558 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0713.g28558 ⟨trivial, a28557, trivial⟩

theorem a28559 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0713.g28559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28560 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0714.g28560 ⟨a28559, a28558, trivial, trivial⟩

theorem a28561 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28561 ⟨trivial, a28560, trivial⟩

theorem a28562 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0714.g28562 ⟨trivial, a28561, trivial, trivial⟩

theorem a28563 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0714.g28563 ⟨trivial, trivial, a28562, trivial⟩

theorem a28564 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0714.g28564 ⟨trivial, trivial, trivial⟩

theorem a28565 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28565 ⟨trivial, a28564, trivial⟩

theorem a28566 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0714.g28566 ⟨trivial, a28565, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28567 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0714.g28567 ⟨a28566, trivial, trivial⟩

theorem a28568 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28568 ⟨trivial, a28567, trivial⟩

theorem a28569 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0714.g28569 ⟨trivial, a28568, trivial, trivial⟩

theorem a28570 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0714.g28570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28571 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0714.g28571 ⟨a28570, trivial, trivial, trivial⟩

theorem a28572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0714.g28572 ⟨trivial, trivial, a28571, trivial⟩

theorem a28573 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0714.g28573 ⟨trivial, trivial, trivial, trivial⟩

theorem a28574 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0714.g28574 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28575 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0714.g28575 ⟨trivial, trivial, a28574, trivial⟩

theorem a28576 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28576 ⟨trivial, a28575, trivial⟩

theorem a28577 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0714.g28577 ⟨trivial, a28576, trivial, trivial, trivial⟩

theorem a28578 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28578 ⟨trivial, a28577, trivial⟩

theorem a28579 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28579 ⟨trivial, a28578, trivial⟩

theorem a28580 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0714.g28580 ⟨trivial, trivial, trivial⟩

theorem a28581 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0714.g28581 ⟨a28580, trivial⟩

theorem a28582 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 255 Block0714.g28582 ⟨a28581, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28583 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0714.g28583 ⟨a28582, a28579, a28573, trivial, trivial, trivial, a28572, trivial⟩

theorem a28584 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0714.g28584 ⟨a28583, trivial, trivial⟩

theorem a28585 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28585 ⟨trivial, a28584, trivial⟩

theorem a28586 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0714.g28586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28587 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0714.g28587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28588 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28588 ⟨trivial, a28587, trivial⟩

theorem a28589 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0714.g28589 ⟨trivial, a28588, trivial, trivial⟩

theorem a28590 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0714.g28590 ⟨trivial, trivial, a28589, trivial⟩

theorem a28591 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0714.g28591 ⟨trivial, trivial, trivial, trivial⟩

theorem a28592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28592 ⟨trivial, a28591, trivial⟩

theorem a28593 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28593 ⟨trivial, a28592, trivial⟩

theorem a28594 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0714.g28594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28595 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0714.g28595 ⟨a28594, a28593, trivial, trivial⟩

theorem a28596 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0714.g28596 ⟨trivial, a28595, trivial⟩

theorem a28597 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 734 Block0714.g28597 ⟨trivial, a28596, trivial, trivial, a28590, trivial, trivial, trivial, trivial, a28586, trivial⟩

theorem a28598 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0714.g28598 ⟨a28597, a28585, a28569, a28563, trivial, trivial, a28555, trivial⟩

theorem a28599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0714.g28599 ⟨a28598, trivial, trivial⟩

theorem a28600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0715.g28600 ⟨trivial, trivial, trivial, trivial⟩

theorem a28601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28601 ⟨trivial, a28600, trivial⟩

theorem a28602 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28603 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0715.g28603 ⟨trivial, trivial, trivial, a28602, trivial⟩

theorem a28604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28604 ⟨trivial, a28603, trivial⟩

theorem a28605 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28606 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28606 ⟨trivial, a28605, trivial⟩

theorem a28607 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28607 ⟨trivial, a28606, trivial⟩

theorem a28608 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0715.g28608 ⟨trivial, a28607, trivial, trivial, trivial, a28604, trivial⟩

theorem a28609 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0715.g28609 ⟨a28608, a28601, trivial, trivial⟩

theorem a28610 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28611 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28611 ⟨trivial, a28610, trivial⟩

theorem a28612 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28612 ⟨trivial, a28611, trivial⟩

theorem a28613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0715.g28613 ⟨trivial, a28612, trivial, trivial, trivial⟩

theorem a28614 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28615 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28615 ⟨trivial, a28614, trivial⟩

theorem a28616 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0715.g28616 ⟨trivial, a28615, trivial, trivial, trivial, trivial, a28613, trivial⟩

theorem a28617 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0715.g28617 ⟨a28616, trivial, a28609, trivial⟩

theorem a28618 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28619 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0715.g28619 ⟨a28618, trivial, trivial⟩

theorem a28620 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28620 ⟨trivial, a28619, trivial⟩

theorem a28621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0715.g28622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0715.g28623 ⟨a28622, a28621, trivial⟩

theorem a28624 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28624 ⟨trivial, a28623, trivial⟩

theorem a28625 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28625 ⟨trivial, a28624, trivial⟩

theorem a28626 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28627 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0715.g28627 ⟨a28626, a28625, trivial⟩

theorem a28628 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0715.g28628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28629 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0715.g28629 ⟨a28628, trivial, trivial, trivial⟩

theorem a28630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28631 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0715.g28631 ⟨trivial, trivial, trivial, trivial, trivial, a28630, trivial⟩

theorem a28632 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0715.g28632 ⟨a28631, a28629, trivial⟩

theorem a28633 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28633 ⟨trivial, a28632, trivial⟩

theorem a28634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0715.g28634 ⟨trivial, trivial, trivial, trivial⟩

theorem a28635 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0715.g28635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28636 ⟨trivial, a28635, trivial⟩

theorem a28637 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0715.g28637 ⟨trivial, a28636, trivial⟩

theorem a28638 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0715.g28638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28639 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0715.g28639 ⟨a28638, a28637, a28634, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
