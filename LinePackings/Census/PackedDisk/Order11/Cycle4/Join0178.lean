module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0712
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0713
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0714
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0715
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0177

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a28480 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0712.g28480 ⟨trivial, a28479, trivial, trivial, trivial, trivial, a28476, trivial⟩

theorem a28481 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0712.g28481 ⟨a28480, a28474, a28470, a28469, trivial, trivial⟩

theorem a28482 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0712.g28482 ⟨a28481, a28468, trivial⟩

theorem a28483 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0712.g28483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28484 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0712.g28484 ⟨a28483, trivial, trivial⟩

theorem a28485 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0712.g28485 ⟨trivial, trivial, trivial⟩

theorem a28486 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28486 ⟨trivial, a28485, trivial⟩

theorem a28487 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0712.g28487 ⟨trivial, a28486, trivial, trivial⟩

theorem a28488 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28488 ⟨trivial, a28487, trivial⟩

theorem a28489 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0712.g28489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28490 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0712.g28490 ⟨a28489, a28488, trivial, trivial, a28484, trivial⟩

theorem a28491 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0712.g28491 ⟨a28490, a28482, trivial⟩

theorem a28492 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0712.g28492 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28493 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0712.g28493 ⟨a28492, trivial, trivial⟩

theorem a28494 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0712.g28494 ⟨a28493, trivial⟩

theorem a28495 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0712.g28495 ⟨trivial, trivial, trivial, trivial⟩

theorem a28496 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0712.g28496 ⟨trivial, trivial, trivial⟩

theorem a28497 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0712.g28497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28498 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0712.g28498 ⟨a28497, a28496, trivial⟩

theorem a28499 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28499 ⟨trivial, a28498, trivial⟩

theorem a28500 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0712.g28500 ⟨trivial, trivial, trivial, trivial⟩

theorem a28501 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28501 ⟨trivial, a28500, trivial⟩

theorem a28502 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0712.g28502 ⟨trivial, a28501, trivial, trivial, trivial, trivial, trivial⟩

theorem a28503 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0712.g28503 ⟨a28502, a28499, trivial, a28495, trivial, trivial⟩

theorem a28504 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0712.g28504 ⟨a28503, a28494, trivial⟩

theorem a28505 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0712.g28505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28506 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0712.g28506 ⟨a28505, trivial, trivial⟩

theorem a28507 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28507 ⟨trivial, a28506, trivial⟩

theorem a28508 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0712.g28508 ⟨trivial, trivial, trivial⟩

theorem a28509 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0712.g28509 ⟨trivial, trivial, trivial, trivial⟩

theorem a28510 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28510 ⟨trivial, a28509, trivial⟩

theorem a28511 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0712.g28511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28512 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0712.g28512 ⟨a28511, a28510, trivial, trivial, a28508, trivial⟩

theorem a28513 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0712.g28513 ⟨a28512, a28507, a28504, trivial⟩

theorem a28514 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28514 ⟨trivial, a28513, trivial⟩

theorem a28515 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0712.g28515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28516 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0712.g28516 ⟨a28515, trivial, trivial⟩

theorem a28517 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0712.g28517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28518 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0712.g28518 ⟨a28517, trivial, trivial⟩

theorem a28519 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0712.g28519 ⟨trivial, a28518, trivial⟩

theorem a28520 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0713.g28520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28521 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0713.g28521 ⟨a28520, a28519, a28516, trivial⟩

theorem a28522 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0713.g28522 ⟨trivial, trivial, trivial, trivial⟩

theorem a28523 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28523 ⟨trivial, a28522, trivial⟩

theorem a28524 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0713.g28524 ⟨trivial, a28523, trivial, trivial, trivial, trivial, trivial⟩

theorem a28525 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0713.g28525 ⟨a28524, trivial, trivial, trivial⟩

theorem a28526 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0713.g28526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28527 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0713.g28527 ⟨a28526, trivial, trivial, trivial⟩

theorem a28528 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28528 ⟨trivial, a28527, trivial⟩

theorem a28529 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0713.g28529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28530 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0713.g28530 ⟨a28529, a28528, trivial, a28525, trivial⟩

theorem a28531 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28531 ⟨trivial, a28530, trivial⟩

theorem a28532 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0713.g28532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28533 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0713.g28533 ⟨trivial, trivial, trivial⟩

theorem a28534 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0713.g28534 ⟨trivial, a28533, trivial, trivial, trivial, trivial⟩

theorem a28535 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28535 ⟨trivial, a28534, trivial⟩

theorem a28536 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0713.g28536 ⟨trivial, a28535, trivial, trivial, trivial, trivial, a28532, trivial⟩

theorem a28537 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0713.g28537 ⟨a28536, a28531, trivial, trivial, trivial, trivial, a28521, trivial⟩

theorem a28538 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0713.g28538 ⟨a28537, a28514, trivial, trivial, a28491, trivial⟩

theorem a28539 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0713.g28539 ⟨a28538, a28466, a28412, trivial⟩

theorem a28540 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0713.g28540 ⟨trivial, trivial, trivial⟩

theorem a28541 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0713.g28541 ⟨trivial, a28540, trivial, trivial⟩

theorem a28542 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0713.g28542 ⟨a28541, trivial⟩

theorem a28543 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0713.g28543 ⟨trivial, trivial, trivial, trivial⟩

theorem a28544 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0713.g28544 ⟨a28543, a28542, trivial⟩

theorem a28545 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0713.g28545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28546 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0713.g28546 ⟨a28545, trivial, trivial⟩

theorem a28547 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28547 ⟨trivial, a28546, trivial⟩

theorem a28548 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28548 ⟨trivial, a28547, trivial⟩

theorem a28549 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0713.g28549 ⟨trivial, trivial, trivial⟩

theorem a28550 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0713.g28550 ⟨trivial, trivial, trivial, trivial⟩

theorem a28551 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28551 ⟨trivial, a28550, trivial⟩

theorem a28552 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0713.g28552 ⟨trivial, a28551, trivial, trivial, a28549, trivial⟩

theorem a28553 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0713.g28553 ⟨a28552, a28548, a28544, trivial⟩

theorem a28554 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0713.g28554 ⟨trivial, a28553, trivial⟩

theorem a28555 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0713.g28555 ⟨a28554, a28539, trivial⟩

theorem a28556 : GoodAt (mkPar 11 4) tab11 [4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0713.g28556 ⟨a28555, a28344, trivial⟩

theorem a28557 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0713.g28557 ⟨trivial, trivial, trivial, trivial⟩

theorem a28558 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0713.g28558 ⟨a28557, trivial⟩

theorem a28559 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0713.g28559 ⟨a28558, trivial⟩

theorem a28560 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0714.g28560 ⟨trivial, trivial, trivial, trivial⟩

theorem a28561 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0714.g28561 ⟨a28560, trivial⟩

theorem a28562 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0714.g28562 ⟨trivial, a28561, trivial, trivial⟩

theorem a28563 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0714.g28563 ⟨a28562, a28559, trivial⟩

theorem a28564 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0714.g28564 ⟨trivial, trivial, trivial⟩

theorem a28565 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0714.g28565 ⟨trivial, trivial, trivial, trivial, a28564, trivial⟩

theorem a28566 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0714.g28566 ⟨a28565, trivial, trivial, trivial⟩

theorem a28567 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28567 ⟨trivial, a28566, trivial⟩

theorem a28568 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0714.g28568 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28569 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0714.g28569 ⟨a28568, a28567, trivial, trivial⟩

theorem a28570 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0714.g28570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28571 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28571 ⟨trivial, a28570, trivial⟩

theorem a28572 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0714.g28572 ⟨trivial, a28571, trivial, trivial⟩

theorem a28573 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0714.g28573 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28574 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0714.g28574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28575 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0714.g28575 ⟨a28574, trivial, a28573, trivial⟩

theorem a28576 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0714.g28576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28577 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0714.g28577 ⟨a28576, trivial, trivial, trivial, trivial, trivial⟩

theorem a28578 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0714.g28578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28579 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0714.g28579 ⟨a28578, trivial, a28577, trivial⟩

theorem a28580 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28580 ⟨trivial, a28579, trivial⟩

theorem a28581 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28581 ⟨trivial, a28580, trivial⟩

theorem a28582 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0714.g28582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28583 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0714.g28583 ⟨trivial, trivial, trivial, trivial, a28582, trivial⟩

theorem a28584 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28584 ⟨trivial, a28583, trivial⟩

theorem a28585 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0714.g28585 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28586 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0714.g28586 ⟨trivial, trivial, a28585, trivial⟩

theorem a28587 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28587 ⟨trivial, a28586, trivial⟩

theorem a28588 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0714.g28588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28589 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0714.g28589 ⟨a28588, a28587, trivial, trivial, trivial, trivial, trivial, a28584, trivial⟩

theorem a28590 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0714.g28590 ⟨a28589, a28581, trivial, a28575, trivial, trivial⟩

theorem a28591 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28591 ⟨trivial, a28590, trivial⟩

theorem a28592 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0714.g28592 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28593 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0714.g28593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28594 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28594 ⟨trivial, a28593, trivial⟩

theorem a28595 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28595 ⟨trivial, a28594, trivial⟩

theorem a28596 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0714.g28596 ⟨trivial, a28595, trivial, trivial, trivial, trivial, trivial⟩

theorem a28597 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0714.g28597 ⟨trivial, a28596, trivial⟩

theorem a28598 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0714.g28598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28599 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0714.g28599 ⟨a28598, a28597, trivial, trivial, trivial, trivial, a28592, trivial⟩

theorem a28600 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 11 Block0715.g28600 ⟨a28599, a28591, trivial, a28572, trivial, trivial, trivial⟩

theorem a28601 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0715.g28601 ⟨a28600, a28569, trivial, trivial⟩

theorem a28602 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0715.g28602 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28603 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28603 ⟨trivial, a28602, trivial⟩

theorem a28604 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0715.g28604 ⟨trivial, a28603, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28605 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0715.g28605 ⟨a28604, trivial, trivial, trivial⟩

theorem a28606 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0715.g28606 ⟨trivial, trivial, trivial, trivial⟩

theorem a28607 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28607 ⟨trivial, a28606, trivial⟩

theorem a28608 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0715.g28608 ⟨trivial, trivial, trivial, trivial⟩

theorem a28609 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28609 ⟨trivial, a28608, trivial⟩

theorem a28610 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0715.g28610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28611 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0715.g28611 ⟨a28610, a28609, trivial, trivial⟩

theorem a28612 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28612 ⟨trivial, a28611, trivial⟩

theorem a28613 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0715.g28613 ⟨trivial, a28612, trivial, trivial⟩

theorem a28614 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0715.g28614 ⟨trivial, trivial, trivial⟩

theorem a28615 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0715.g28615 ⟨trivial, a28614, trivial, trivial, trivial⟩

theorem a28616 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0715.g28616 ⟨trivial, trivial, trivial, trivial⟩

theorem a28617 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0715.g28617 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28618 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28618 ⟨trivial, a28617, trivial⟩

theorem a28619 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0715.g28619 ⟨trivial, a28618, trivial, trivial, trivial, trivial⟩

theorem a28620 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28620 ⟨trivial, a28619, trivial⟩

theorem a28621 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0715.g28621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28622 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0715.g28622 ⟨a28621, a28620, trivial, a28616, trivial, trivial, trivial, a28615, trivial⟩

theorem a28623 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0715.g28623 ⟨a28622, a28613, a28607, trivial, a28605, trivial⟩

theorem a28624 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0715.g28624 ⟨a28623, a28601, trivial⟩

theorem a28625 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0715.g28625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28626 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0715.g28626 ⟨a28625, trivial, trivial, trivial⟩

theorem a28627 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28627 ⟨trivial, a28626, trivial⟩

theorem a28628 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28628 ⟨trivial, a28627, trivial⟩

theorem a28629 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0715.g28629 ⟨a28628, a28624, trivial⟩

theorem a28630 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0715.g28630 ⟨trivial, trivial, trivial, trivial⟩

theorem a28631 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0715.g28631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28632 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0715.g28632 ⟨trivial, trivial, trivial, a28631, trivial, trivial⟩

theorem a28633 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0715.g28633 ⟨trivial, a28632, trivial⟩

theorem a28634 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0715.g28634 ⟨trivial, a28633, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28635 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0715.g28635 ⟨a28634, a28630, trivial, trivial⟩

theorem a28636 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0715.g28636 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28637 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0715.g28637 ⟨a28636, a28635, trivial⟩

theorem a28638 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0715.g28638 ⟨trivial, trivial, trivial, trivial⟩

theorem a28639 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0715.g28639 ⟨a28638, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
