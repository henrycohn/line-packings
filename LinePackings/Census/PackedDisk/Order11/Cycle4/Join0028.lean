module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0112
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0113
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0114
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0115
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0027

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a4480 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4480 ⟨a4479, a4478, trivial⟩

theorem a4481 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4482 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4482 ⟨a4481, a4480, trivial⟩

theorem a4483 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4483 ⟨trivial, trivial, trivial, trivial⟩

theorem a4484 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4484 ⟨trivial, a4483, trivial⟩

theorem a4485 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4486 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0112.g4486 ⟨a4485, a4484, trivial, trivial, trivial, trivial⟩

theorem a4487 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4488 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4488 ⟨a4487, a4486, trivial⟩

theorem a4489 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4489 ⟨trivial, a4488, trivial⟩

theorem a4490 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4490 ⟨trivial, a4489, trivial⟩

theorem a4491 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4492 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4492 ⟨trivial, a4491, trivial⟩

theorem a4493 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4493 ⟨trivial, a4492, trivial⟩

theorem a4494 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0112.g4494 ⟨trivial, trivial, trivial⟩

theorem a4495 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0112.g4495 ⟨trivial, trivial, a4494, trivial⟩

theorem a4496 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4496 ⟨trivial, a4495, trivial⟩

theorem a4497 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0112.g4497 ⟨trivial, a4496, trivial, trivial, trivial, a4493, trivial⟩

theorem a4498 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0112.g4498 ⟨a4497, a4490, a4482, trivial⟩

theorem a4499 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4500 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0112.g4500 ⟨trivial, trivial, a4499, trivial⟩

theorem a4501 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4502 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0112.g4502 ⟨a4501, trivial, trivial, trivial, trivial⟩

theorem a4503 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4503 ⟨trivial, a4502, trivial⟩

theorem a4504 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0112.g4504 ⟨trivial, a4503, a4500, trivial⟩

theorem a4505 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4505 ⟨trivial, trivial, trivial, trivial⟩

theorem a4506 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0112.g4506 ⟨trivial, trivial, a4505, trivial⟩

theorem a4507 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4508 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0112.g4508 ⟨a4507, trivial, trivial, trivial, trivial, trivial⟩

theorem a4509 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4510 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0112.g4510 ⟨a4509, trivial, a4508, trivial⟩

theorem a4511 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4511 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4512 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4512 ⟨trivial, a4511, trivial⟩

theorem a4513 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0112.g4513 ⟨trivial, a4512, trivial, trivial, trivial, trivial⟩

theorem a4514 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4514 ⟨a4513, a4510, trivial⟩

theorem a4515 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0112.g4515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4516 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4517 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0112.g4517 ⟨a4516, trivial, a4515, trivial⟩

theorem a4518 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4518 ⟨trivial, trivial, trivial, trivial⟩

theorem a4519 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4519 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4520 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4520 ⟨trivial, a4519, trivial⟩

theorem a4521 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0113.g4521 ⟨trivial, a4520, trivial, trivial, trivial, a4518, trivial⟩

theorem a4522 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0113.g4522 ⟨a4521, a4517, trivial⟩

theorem a4523 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4523 ⟨trivial, a4522, trivial⟩

theorem a4524 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0113.g4524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4525 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4525 ⟨trivial, trivial, a4524, trivial⟩

theorem a4526 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4526 ⟨trivial, a4525, trivial⟩

theorem a4527 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4527 ⟨trivial, trivial, trivial, trivial⟩

theorem a4528 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4528 ⟨trivial, a4527, trivial⟩

theorem a4529 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0113.g4529 ⟨trivial, a4528, trivial, trivial⟩

theorem a4530 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4530 ⟨trivial, a4529, trivial⟩

theorem a4531 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0113.g4531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4532 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0113.g4532 ⟨a4531, a4530, trivial, trivial, trivial, a4526, trivial⟩

theorem a4533 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0113.g4533 ⟨a4532, a4523, a4514, trivial⟩

theorem a4534 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4534 ⟨trivial, trivial, trivial, trivial⟩

theorem a4535 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4535 ⟨trivial, a4534, trivial⟩

theorem a4536 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0113.g4536 ⟨a4535, a4533, trivial⟩

theorem a4537 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0113.g4537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4538 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4538 ⟨trivial, trivial, a4537, trivial⟩

theorem a4539 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4539 ⟨trivial, a4538, trivial⟩

theorem a4540 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0113.g4540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4541 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4541 ⟨trivial, trivial, a4540, trivial⟩

theorem a4542 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4542 ⟨trivial, a4541, trivial⟩

theorem a4543 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4543 ⟨trivial, a4542, trivial⟩

theorem a4544 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0113.g4544 ⟨trivial, a4543, trivial, a4539, trivial⟩

theorem a4545 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4545 ⟨trivial, trivial, trivial, trivial⟩

theorem a4546 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4547 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4547 ⟨trivial, trivial, a4546, trivial⟩

theorem a4548 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4549 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4549 ⟨trivial, trivial, a4548, trivial⟩

theorem a4550 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4550 ⟨trivial, a4549, trivial⟩

theorem a4551 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0113.g4551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4552 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0113.g4552 ⟨a4551, a4550, trivial, a4547, trivial⟩

theorem a4553 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4553 ⟨trivial, a4552, trivial⟩

theorem a4554 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0113.g4554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4555 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 10 Block0113.g4555 ⟨a4554, a4553, trivial, a4545, trivial, a4544, trivial⟩

theorem a4556 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0113.g4556 ⟨a4555, a4536, a4506, a4504, trivial, a4498, trivial⟩

theorem a4557 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0113.g4557 ⟨a4556, a4473, a4401, a4395, trivial, trivial⟩

theorem a4558 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0113.g4558 ⟨a4557, trivial, trivial⟩

theorem a4559 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4559 ⟨trivial, trivial, trivial, trivial⟩

theorem a4560 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0114.g4560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4561 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0114.g4561 ⟨a4560, trivial, trivial, a4559, trivial⟩

theorem a4562 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0114.g4562 ⟨a4561, trivial, trivial⟩

theorem a4563 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0114.g4563 ⟨a4562, trivial⟩

theorem a4564 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0114.g4564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4565 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0114.g4565 ⟨a4564, trivial, trivial, trivial⟩

theorem a4566 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0114.g4566 ⟨a4565, a4563, trivial⟩

theorem a4567 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0114.g4567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4568 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0114.g4568 ⟨a4567, trivial, trivial, trivial⟩

theorem a4569 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0114.g4569 ⟨a4568, trivial⟩

theorem a4570 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0114.g4570 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4571 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0114.g4571 ⟨a4570, a4569, trivial⟩

theorem a4572 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4572 ⟨trivial, trivial, trivial, trivial⟩

theorem a4573 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4573 ⟨trivial, a4572, trivial⟩

theorem a4574 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4574 ⟨trivial, trivial, trivial, trivial⟩

theorem a4575 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4576 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4576 ⟨trivial, a4575, trivial⟩

theorem a4577 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0114.g4577 ⟨trivial, a4576, trivial, trivial, trivial, trivial, a4574, trivial⟩

theorem a4578 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0114.g4578 ⟨a4577, a4573, trivial, trivial, a4571, trivial⟩

theorem a4579 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0114.g4579 ⟨a4578, a4566, trivial⟩

theorem a4580 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4580 ⟨trivial, trivial, trivial⟩

theorem a4581 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0114.g4581 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4582 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0114.g4582 ⟨a4581, trivial, trivial⟩

theorem a4583 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4583 ⟨trivial, a4582, trivial⟩

theorem a4584 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4584 ⟨trivial, trivial, trivial⟩

theorem a4585 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4585 ⟨trivial, trivial, trivial, trivial⟩

theorem a4586 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4586 ⟨trivial, a4585, trivial⟩

theorem a4587 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0114.g4587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4588 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0114.g4588 ⟨a4587, a4586, trivial, trivial, a4584, trivial⟩

theorem a4589 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0114.g4589 ⟨a4588, a4583, a4580, trivial⟩

theorem a4590 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4590 ⟨trivial, a4589, trivial⟩

theorem a4591 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4591 ⟨trivial, a4590, trivial⟩

theorem a4592 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4592 ⟨trivial, a4591, trivial⟩

theorem a4593 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4593 ⟨trivial, trivial, trivial⟩

theorem a4594 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4594 ⟨trivial, trivial, trivial, trivial⟩

theorem a4595 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4595 ⟨trivial, a4594, trivial⟩

theorem a4596 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0114.g4596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4597 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0114.g4597 ⟨a4596, a4595, trivial, trivial, trivial⟩

theorem a4598 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0114.g4598 ⟨a4597, a4593, trivial⟩

theorem a4599 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4599 ⟨trivial, trivial, trivial⟩

theorem a4600 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4601 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0115.g4601 ⟨a4600, trivial, trivial, a4599, trivial⟩

theorem a4602 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0115.g4602 ⟨a4601, a4598, trivial⟩

theorem a4603 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4603 ⟨trivial, a4602, trivial⟩

theorem a4604 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4604 ⟨trivial, a4603, trivial⟩

theorem a4605 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4606 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0115.g4606 ⟨trivial, trivial, trivial, a4605, trivial⟩

theorem a4607 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0115.g4607 ⟨a4606, trivial, trivial⟩

theorem a4608 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4608 ⟨trivial, a4607, trivial⟩

theorem a4609 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0115.g4609 ⟨trivial, trivial, trivial⟩

theorem a4610 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4610 ⟨trivial, a4609, trivial⟩

theorem a4611 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4611 ⟨trivial, trivial, trivial, trivial⟩

theorem a4612 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0115.g4612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4611, trivial⟩

theorem a4613 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0115.g4613 ⟨a4612, a4610, trivial, trivial, trivial⟩

theorem a4614 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0115.g4614 ⟨a4613, a4608, trivial⟩

theorem a4615 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4615 ⟨trivial, trivial, trivial, trivial⟩

theorem a4616 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4616 ⟨trivial, a4615, trivial⟩

theorem a4617 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0115.g4617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4618 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0115.g4618 ⟨a4617, a4616, trivial⟩

theorem a4619 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4619 ⟨trivial, trivial, trivial, trivial⟩

theorem a4620 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4620 ⟨trivial, a4619, trivial⟩

theorem a4621 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4621 ⟨trivial, trivial, trivial, trivial⟩

theorem a4622 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4623 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4623 ⟨trivial, a4622, trivial⟩

theorem a4624 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0115.g4624 ⟨trivial, a4623, trivial, trivial, trivial, trivial, trivial, a4621, trivial⟩

theorem a4625 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0115.g4625 ⟨a4624, a4620, trivial, trivial, a4618, trivial⟩

theorem a4626 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0115.g4626 ⟨a4625, a4614, trivial⟩

theorem a4627 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4627 ⟨trivial, a4626, trivial⟩

theorem a4628 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0115.g4628 ⟨trivial, trivial, trivial⟩

theorem a4629 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0115.g4629 ⟨trivial, trivial, trivial⟩

theorem a4630 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4630 ⟨trivial, a4629, trivial⟩

theorem a4631 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0115.g4631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4632 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0115.g4632 ⟨a4631, a4630, a4628, trivial⟩

theorem a4633 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4633 ⟨trivial, trivial, trivial, trivial⟩

theorem a4634 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4634 ⟨trivial, a4633, trivial⟩

theorem a4635 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0115.g4635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4636 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0115.g4636 ⟨a4635, a4634, trivial, trivial, trivial⟩

theorem a4637 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4637 ⟨trivial, a4636, trivial⟩

theorem a4638 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4638 ⟨trivial, a4637, trivial⟩

theorem a4639 : GoodAt (mkPar 11 4) tab11 [3, 5, 1, 0, 1, 0, 3, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4639 ⟨trivial, a4638, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
