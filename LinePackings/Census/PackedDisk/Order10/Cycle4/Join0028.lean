module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0112
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0113
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0114
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0115
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0027

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a4480 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0112.g4480 ⟨trivial, trivial, trivial⟩

theorem a4481 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4482 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4482 ⟨trivial, a4481, trivial⟩

theorem a4483 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4483 ⟨trivial, trivial, trivial, trivial⟩

theorem a4484 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0112.g4484 ⟨trivial, trivial, trivial, trivial, trivial, a4483, trivial⟩

theorem a4485 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0112.g4485 ⟨a4484, trivial, trivial, trivial, a4482, trivial⟩

theorem a4486 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0112.g4486 ⟨a4485, a4480, a4479, trivial⟩

theorem a4487 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0112.g4487 ⟨trivial, trivial, trivial⟩

theorem a4488 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4488 ⟨trivial, trivial, trivial, trivial⟩

theorem a4489 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4490 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4490 ⟨trivial, a4489, trivial⟩

theorem a4491 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4491 ⟨trivial, a4490, trivial⟩

theorem a4492 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0112.g4492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4493 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0112.g4493 ⟨a4492, a4491, a4488, a4487, trivial⟩

theorem a4494 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4494 ⟨trivial, trivial, trivial, trivial⟩

theorem a4495 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0112.g4495 ⟨a4494, trivial⟩

theorem a4496 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0112.g4496 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4497 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0112.g4497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4496, trivial⟩

theorem a4498 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0112.g4498 ⟨a4497, a4495, trivial, trivial, trivial, a4493, trivial⟩

theorem a4499 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4499 ⟨a4498, a4486, trivial⟩

theorem a4500 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4500 ⟨trivial, a4499, trivial⟩

theorem a4501 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0112.g4501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4502 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0112.g4502 ⟨a4501, trivial, trivial, trivial⟩

theorem a4503 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4504 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4504 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4505 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4505 ⟨trivial, a4504, trivial⟩

theorem a4506 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0112.g4506 ⟨trivial, a4505, trivial, trivial, trivial, a4503, trivial⟩

theorem a4507 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0112.g4507 ⟨a4506, trivial, a4502, trivial⟩

theorem a4508 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4508 ⟨trivial, trivial, trivial, trivial⟩

theorem a4509 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4509 ⟨trivial, a4508, trivial⟩

theorem a4510 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4510 ⟨trivial, a4509, trivial⟩

theorem a4511 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4511 ⟨trivial, a4510, trivial⟩

theorem a4512 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4513 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4514 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4514 ⟨a4513, a4512, trivial⟩

theorem a4515 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4515 ⟨trivial, a4514, trivial⟩

theorem a4516 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4516 ⟨trivial, a4515, trivial⟩

theorem a4517 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4518 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0112.g4518 ⟨a4517, trivial, trivial, trivial⟩

theorem a4519 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0112.g4519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4520 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0113.g4520 ⟨a4519, trivial, trivial, trivial⟩

theorem a4521 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4521 ⟨trivial, a4520, trivial⟩

theorem a4522 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4523 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4524 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4524 ⟨trivial, a4523, trivial⟩

theorem a4525 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0113.g4525 ⟨trivial, a4524, trivial, trivial, trivial, trivial, a4522, trivial⟩

theorem a4526 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0113.g4526 ⟨a4525, a4521, a4518, trivial⟩

theorem a4527 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4527 ⟨trivial, a4526, trivial⟩

theorem a4528 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4529 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0113.g4529 ⟨trivial, trivial, trivial, a4528, trivial⟩

theorem a4530 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4530 ⟨trivial, trivial, trivial, trivial⟩

theorem a4531 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4531 ⟨trivial, a4530, trivial⟩

theorem a4532 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4532 ⟨trivial, a4531, trivial⟩

theorem a4533 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4534 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4535 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4535 ⟨trivial, a4534, trivial⟩

theorem a4536 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0113.g4536 ⟨trivial, a4535, trivial, a4533, trivial⟩

theorem a4537 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4537 ⟨trivial, a4536, trivial⟩

theorem a4538 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0113.g4538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4539 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0113.g4539 ⟨a4538, a4537, a4532, trivial, trivial, trivial, a4529, trivial⟩

theorem a4540 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0113.g4540 ⟨a4539, a4527, a4516, a4511, trivial, trivial, a4507, trivial⟩

theorem a4541 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0113.g4541 ⟨a4540, a4500, trivial, trivial⟩

theorem a4542 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0113.g4542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4543 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0113.g4543 ⟨a4542, trivial, trivial, trivial⟩

theorem a4544 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4544 ⟨trivial, a4543, trivial⟩

theorem a4545 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0113.g4545 ⟨a4544, a4541, trivial⟩

theorem a4546 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0113.g4546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4547 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0113.g4547 ⟨a4546, trivial, trivial⟩

theorem a4548 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4548 ⟨trivial, a4547, trivial⟩

theorem a4549 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0113.g4549 ⟨trivial, a4548, trivial, trivial, trivial⟩

theorem a4550 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4550 ⟨trivial, trivial, trivial, trivial⟩

theorem a4551 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4551 ⟨trivial, trivial, a4550, trivial⟩

theorem a4552 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0113.g4552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4553 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0113.g4553 ⟨a4552, trivial, a4551, trivial⟩

theorem a4554 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4555 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0113.g4555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4556 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0113.g4556 ⟨a4555, trivial, trivial, trivial, trivial, trivial, a4554, trivial⟩

theorem a4557 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0113.g4557 ⟨a4556, a4553, trivial⟩

theorem a4558 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4558 ⟨trivial, a4557, trivial⟩

theorem a4559 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4559 ⟨trivial, trivial, trivial, trivial⟩

theorem a4560 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0114.g4560 ⟨trivial, trivial, a4559, trivial⟩

theorem a4561 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4562 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4562 ⟨trivial, trivial, trivial, trivial⟩

theorem a4563 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0114.g4563 ⟨trivial, trivial, a4562, trivial⟩

theorem a4564 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4564 ⟨trivial, a4563, trivial⟩

theorem a4565 : GoodAt (mkPar 10 4) tab10 [8, 3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0114.g4565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4566 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0114.g4566 ⟨a4565, a4564, trivial, a4561, trivial, trivial, trivial, trivial, a4560, trivial⟩

theorem a4567 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0114.g4567 ⟨a4566, a4558, a4549, trivial, trivial⟩

theorem a4568 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4568 ⟨trivial, trivial, trivial, trivial⟩

theorem a4569 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0114.g4569 ⟨trivial, trivial, a4568, trivial⟩

theorem a4570 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0114.g4570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4571 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0114.g4571 ⟨a4570, trivial, trivial, trivial⟩

theorem a4572 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4573 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0114.g4573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4574 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0114.g4574 ⟨a4573, trivial, trivial, trivial, trivial, trivial, a4572, trivial⟩

theorem a4575 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0114.g4575 ⟨a4574, trivial, a4571, trivial⟩

theorem a4576 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4576 ⟨trivial, a4575, trivial⟩

theorem a4577 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4578 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4578 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4579 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0114.g4579 ⟨trivial, trivial, trivial, a4578, trivial⟩

theorem a4580 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4580 ⟨trivial, a4579, trivial⟩

theorem a4581 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0114.g4581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4582 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0114.g4582 ⟨a4581, a4580, trivial, trivial, trivial, trivial, trivial, a4577, trivial⟩

theorem a4583 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0114.g4583 ⟨a4582, a4576, trivial, trivial, trivial⟩

theorem a4584 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4584 ⟨trivial, a4583, trivial⟩

theorem a4585 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4585 ⟨trivial, trivial, trivial, trivial⟩

theorem a4586 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4586 ⟨trivial, a4585, trivial⟩

theorem a4587 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0114.g4587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4588 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0114.g4588 ⟨a4587, a4586, trivial, trivial, trivial, trivial⟩

theorem a4589 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4589 ⟨trivial, trivial, trivial, trivial⟩

theorem a4590 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4590 ⟨trivial, trivial, trivial, trivial⟩

theorem a4591 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0114.g4591 ⟨trivial, trivial, trivial, a4590, trivial⟩

theorem a4592 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4592 ⟨trivial, a4591, trivial⟩

theorem a4593 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0114.g4593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4594 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0114.g4594 ⟨a4593, a4592, trivial, trivial, trivial, trivial⟩

theorem a4595 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4595 ⟨trivial, a4594, trivial⟩

theorem a4596 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0114.g4596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4597 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0114.g4597 ⟨a4596, a4595, trivial, a4589, trivial, trivial, a4588, trivial⟩

theorem a4598 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0114.g4598 ⟨a4597, a4584, a4569, trivial, trivial, a4567, trivial⟩

theorem a4599 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0114.g4599 ⟨a4598, a4545, a4478, trivial⟩

theorem a4600 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0115.g4600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4601 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0115.g4601 ⟨a4600, trivial, trivial⟩

theorem a4602 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4602 ⟨trivial, a4601, trivial⟩

theorem a4603 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0115.g4603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4604 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0115.g4604 ⟨a4603, a4602, trivial, trivial⟩

theorem a4605 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0115.g4605 ⟨trivial, trivial, trivial⟩

theorem a4606 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4606 ⟨trivial, a4605, trivial⟩

theorem a4607 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4608 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0115.g4608 ⟨a4607, a4606, trivial, trivial⟩

theorem a4609 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4609 ⟨trivial, a4608, trivial⟩

theorem a4610 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0115.g4610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4611 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0115.g4611 ⟨a4610, a4609, a4604, trivial⟩

theorem a4612 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4612 ⟨trivial, a4611, trivial⟩

theorem a4613 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0115.g4613 ⟨a4612, a4599, trivial⟩

theorem a4614 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4615 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0115.g4615 ⟨trivial, trivial, trivial, a4614, trivial⟩

theorem a4616 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4616 ⟨trivial, trivial, trivial, trivial⟩

theorem a4617 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4618 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0115.g4618 ⟨trivial, trivial, trivial, a4617, trivial⟩

theorem a4619 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0115.g4619 ⟨trivial, trivial, trivial, trivial, trivial, a4618, trivial⟩

theorem a4620 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0115.g4620 ⟨a4619, a4616, a4615, trivial⟩

theorem a4621 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4622 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4623 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0115.g4623 ⟨a4622, trivial, trivial, trivial, trivial, a4621, trivial⟩

theorem a4624 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0115.g4624 ⟨a4623, a4620, trivial⟩

theorem a4625 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4625 ⟨trivial, a4624, trivial⟩

theorem a4626 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4627 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4627 ⟨trivial, trivial, a4626, trivial⟩

theorem a4628 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4628 ⟨trivial, a4627, trivial⟩

theorem a4629 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0115.g4629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4630 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0115.g4630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4631 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4631 ⟨trivial, trivial, trivial, trivial⟩

theorem a4632 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4632 ⟨trivial, trivial, a4631, trivial⟩

theorem a4633 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4633 ⟨trivial, a4632, trivial⟩

theorem a4634 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4635 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0115.g4635 ⟨a4634, a4633, trivial, a4630, a4629, trivial, a4628, trivial⟩

theorem a4636 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0115.g4636 ⟨a4635, a4625, trivial, trivial⟩

theorem a4637 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4638 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0115.g4638 ⟨a4637, trivial, trivial⟩

theorem a4639 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4639 ⟨trivial, trivial, a4638, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
