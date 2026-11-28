module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0112
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0113
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0114
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0115
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0027

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a4480 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0112.g4480 ⟨a4479, trivial, trivial, trivial⟩

theorem a4481 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0112.g4481 ⟨trivial, trivial, trivial, trivial⟩

theorem a4482 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4482 ⟨trivial, a4481, trivial⟩

theorem a4483 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4483 ⟨trivial, a4482, trivial⟩

theorem a4484 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0112.g4484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4485 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0112.g4485 ⟨a4484, a4483, trivial, trivial⟩

theorem a4486 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4486 ⟨trivial, a4485, trivial⟩

theorem a4487 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4487 ⟨trivial, a4486, trivial⟩

theorem a4488 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0112.g4488 ⟨trivial, trivial, trivial⟩

theorem a4489 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4489 ⟨trivial, a4488, trivial⟩

theorem a4490 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block0112.g4490 ⟨trivial, trivial, a4489, trivial, trivial, trivial, trivial, trivial⟩

theorem a4491 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0112.g4491 ⟨a4490, a4487, trivial, trivial⟩

theorem a4492 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4492 ⟨trivial, a4491, trivial⟩

theorem a4493 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0112.g4493 ⟨trivial, trivial, trivial, trivial⟩

theorem a4494 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0112.g4494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4495 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4495 ⟨trivial, a4494, trivial⟩

theorem a4496 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0112.g4496 ⟨trivial, a4495, trivial, trivial, trivial, a4493, trivial⟩

theorem a4497 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0112.g4497 ⟨a4496, a4492, a4480, trivial⟩

theorem a4498 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0112.g4498 ⟨trivial, trivial, trivial⟩

theorem a4499 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0112.g4499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4500 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0112.g4500 ⟨a4499, a4498, trivial, trivial⟩

theorem a4501 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0112.g4501 ⟨trivial, trivial, trivial, trivial⟩

theorem a4502 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4502 ⟨trivial, a4501, trivial⟩

theorem a4503 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4503 ⟨trivial, a4502, trivial⟩

theorem a4504 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0112.g4504 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4505 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0112.g4505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a4504, trivial⟩

theorem a4506 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0112.g4506 ⟨a4505, a4503, trivial, trivial⟩

theorem a4507 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4507 ⟨trivial, a4506, trivial⟩

theorem a4508 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0112.g4508 ⟨trivial, a4507, a4500, trivial⟩

theorem a4509 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0112.g4509 ⟨trivial, trivial, trivial, trivial⟩

theorem a4510 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0112.g4510 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4511 : GoodAt (mkPar 11 5) tab11 [1, 4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4511 ⟨trivial, a4510, trivial⟩

theorem a4512 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0112.g4512 ⟨trivial, a4511, trivial, trivial⟩

theorem a4513 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0112.g4513 ⟨trivial, trivial, trivial, trivial⟩

theorem a4514 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4514 ⟨trivial, a4513, trivial⟩

theorem a4515 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block0112.g4515 ⟨trivial, a4514, a4512, trivial, trivial, trivial, a4509, trivial⟩

theorem a4516 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0112.g4516 ⟨a4515, a4508, trivial, trivial⟩

theorem a4517 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0112.g4517 ⟨trivial, trivial, trivial⟩

theorem a4518 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0112.g4518 ⟨trivial, a4517, trivial⟩

theorem a4519 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0112.g4519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4520 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0113.g4520 ⟨a4519, a4518, trivial, trivial⟩

theorem a4521 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4521 ⟨trivial, a4520, trivial⟩

theorem a4522 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4522 ⟨trivial, a4521, trivial⟩

theorem a4523 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0113.g4523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4524 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0113.g4524 ⟨a4523, a4522, trivial, trivial⟩

theorem a4525 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4525 ⟨trivial, a4524, trivial⟩

theorem a4526 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0113.g4526 ⟨trivial, trivial, trivial, trivial⟩

theorem a4527 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4527 ⟨trivial, a4526, trivial⟩

theorem a4528 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0113.g4528 ⟨trivial, a4527, trivial, trivial, trivial⟩

theorem a4529 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0113.g4529 ⟨trivial, trivial, trivial, trivial⟩

theorem a4530 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0113.g4530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4531 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4531 ⟨trivial, a4530, trivial⟩

theorem a4532 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block0113.g4532 ⟨trivial, a4531, a4529, trivial, trivial, a4528, trivial⟩

theorem a4533 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0113.g4533 ⟨a4532, a4525, a4516, trivial⟩

theorem a4534 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4534 ⟨trivial, a4533, trivial⟩

theorem a4535 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0113.g4535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4536 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0113.g4536 ⟨trivial, a4535, trivial, trivial⟩

theorem a4537 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0113.g4537 ⟨trivial, trivial, trivial, trivial⟩

theorem a4538 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4538 ⟨trivial, a4537, trivial⟩

theorem a4539 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0113.g4539 ⟨trivial, a4538, trivial, a4536, trivial⟩

theorem a4540 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0113.g4540 ⟨trivial, trivial, trivial, trivial⟩

theorem a4541 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4541 ⟨trivial, a4540, trivial⟩

theorem a4542 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0113.g4542 ⟨trivial, a4541, trivial, trivial, trivial⟩

theorem a4543 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0113.g4543 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4544 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4544 ⟨trivial, a4543, trivial⟩

theorem a4545 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0113.g4545 ⟨trivial, a4544, trivial, a4542, trivial⟩

theorem a4546 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4546 ⟨trivial, a4545, trivial⟩

theorem a4547 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0113.g4547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4548 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0113.g4548 ⟨a4547, a4546, trivial, trivial, trivial, trivial, a4539, trivial⟩

theorem a4549 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0113.g4549 ⟨a4548, a4534, trivial, a4497, trivial⟩

theorem a4550 : GoodAt (mkPar 11 5) tab11 [0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0113.g4550 ⟨a4549, trivial⟩

theorem a4551 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0113.g4551 ⟨trivial, trivial, trivial, trivial⟩

theorem a4552 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4552 ⟨trivial, a4551, trivial⟩

theorem a4553 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0113.g4553 ⟨trivial, a4552, trivial, trivial, trivial⟩

theorem a4554 : GoodAt (mkPar 11 5) tab11 [1, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0113.g4554 ⟨a4553, trivial⟩

theorem a4555 : GoodAt (mkPar 11 5) tab11 [5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0113.g4555 ⟨a4554, a4550, trivial⟩

theorem a4556 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0113.g4556 ⟨trivial, trivial, trivial⟩

theorem a4557 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0113.g4557 ⟨trivial, trivial, trivial⟩

theorem a4558 : GoodAt (mkPar 11 5) tab11 [1, 4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0113.g4558 ⟨trivial, a4557, trivial⟩

theorem a4559 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0113.g4559 ⟨trivial, a4558, trivial, trivial⟩

theorem a4560 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0114.g4560 ⟨trivial, a4559, trivial, trivial, trivial, trivial, trivial⟩

theorem a4561 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0114.g4561 ⟨a4560, trivial, trivial⟩

theorem a4562 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0114.g4562 ⟨trivial, trivial, trivial, trivial⟩

theorem a4563 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0114.g4563 ⟨trivial, trivial, trivial, trivial, trivial, a4562, trivial⟩

theorem a4564 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0114.g4564 ⟨a4563, a4561, trivial⟩

theorem a4565 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4565 ⟨trivial, a4564, trivial⟩

theorem a4566 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0114.g4566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4567 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0114.g4567 ⟨a4566, a4565, trivial, a4556, trivial⟩

theorem a4568 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0114.g4568 ⟨trivial, trivial, trivial, trivial⟩

theorem a4569 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0114.g4569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4570 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0114.g4570 ⟨a4569, trivial, trivial⟩

theorem a4571 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4571 ⟨trivial, a4570, trivial⟩

theorem a4572 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0114.g4572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4573 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0114.g4573 ⟨a4572, trivial, trivial⟩

theorem a4574 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4574 ⟨trivial, a4573, trivial⟩

theorem a4575 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4575 ⟨trivial, a4574, trivial⟩

theorem a4576 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0114.g4576 ⟨trivial, a4575, trivial, trivial⟩

theorem a4577 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0114.g4577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4578 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0114.g4578 ⟨a4577, trivial, trivial⟩

theorem a4579 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0114.g4579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4580 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0114.g4580 ⟨a4579, a4578, trivial⟩

theorem a4581 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4581 ⟨trivial, a4580, trivial⟩

theorem a4582 : GoodAt (mkPar 11 5) tab11 [4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0114.g4582 ⟨trivial, trivial, trivial, trivial⟩

theorem a4583 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block0114.g4583 ⟨trivial, trivial, a4582, trivial, trivial, trivial, trivial, trivial⟩

theorem a4584 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0114.g4584 ⟨a4583, a4581, a4576, a4571, trivial⟩

theorem a4585 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4585 ⟨trivial, a4584, trivial⟩

theorem a4586 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0114.g4586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4587 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0114.g4587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4588 : GoodAt (mkPar 11 5) tab11 [6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4588 ⟨trivial, a4587, trivial⟩

theorem a4589 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0114.g4589 ⟨trivial, a4588, trivial, trivial, trivial, trivial, trivial, a4586, trivial⟩

theorem a4590 : GoodAt (mkPar 11 5) tab11 [0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0114.g4590 ⟨a4589, a4585, a4568, trivial, a4567, trivial⟩

theorem a4591 : GoodAt (mkPar 11 5) tab11 [0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0114.g4591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4592 : GoodAt (mkPar 11 5) tab11 [1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0114.g4592 ⟨a4591, trivial⟩

theorem a4593 : GoodAt (mkPar 11 5) tab11 [6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0114.g4593 ⟨a4592, a4590, trivial⟩

theorem a4594 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0114.g4594 ⟨trivial, trivial, trivial⟩

theorem a4595 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4595 ⟨trivial, a4594, trivial⟩

theorem a4596 : GoodAt (mkPar 11 5) tab11 [1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4596 ⟨trivial, a4595, trivial⟩

theorem a4597 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0114.g4597 ⟨trivial, a4596, trivial, trivial⟩

theorem a4598 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0114.g4598 ⟨trivial, a4597, trivial, trivial, trivial⟩

theorem a4599 : GoodAt (mkPar 11 5) tab11 [4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0114.g4599 ⟨trivial, a4598, trivial⟩

theorem a4600 : GoodAt (mkPar 11 5) tab11 [0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0115.g4600 ⟨trivial, a4599, trivial, trivial, trivial, trivial, trivial⟩

theorem a4601 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4601 ⟨trivial, trivial, trivial, trivial⟩

theorem a4602 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0115.g4602 ⟨trivial, a4601, trivial, trivial, trivial⟩

theorem a4603 : GoodAt (mkPar 11 5) tab11 [0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0115.g4603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4604 : GoodAt (mkPar 11 5) tab11 [1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4604 ⟨trivial, a4603, trivial⟩

theorem a4605 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0115.g4605 ⟨trivial, a4604, trivial, trivial⟩

theorem a4606 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4606 ⟨trivial, trivial, trivial, trivial⟩

theorem a4607 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0115.g4607 ⟨trivial, a4606, trivial, trivial, trivial⟩

theorem a4608 : GoodAt (mkPar 11 5) tab11 [4, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4608 ⟨trivial, a4607, trivial⟩

theorem a4609 : GoodAt (mkPar 11 5) tab11 [0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block0115.g4609 ⟨trivial, a4608, a4605, trivial, trivial, a4602, trivial⟩

theorem a4610 : GoodAt (mkPar 11 5) tab11 [5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4610 ⟨trivial, a4609, trivial⟩

theorem a4611 : GoodAt (mkPar 11 5) tab11 [6, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0115.g4611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4612 : GoodAt (mkPar 11 5) tab11 [0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0115.g4612 ⟨a4611, a4610, trivial, trivial, trivial, trivial, a4600, trivial⟩

theorem a4613 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4613 ⟨trivial, trivial, trivial, trivial⟩

theorem a4614 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4614 ⟨trivial, trivial, trivial, trivial⟩

theorem a4615 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4615 ⟨trivial, a4614, trivial⟩

theorem a4616 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0115.g4616 ⟨trivial, a4615, trivial, trivial⟩

theorem a4617 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0115.g4617 ⟨trivial, a4616, a4613, trivial⟩

theorem a4618 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4618 ⟨trivial, a4617, trivial⟩

theorem a4619 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0115.g4619 ⟨trivial, a4618, trivial, trivial, trivial, trivial⟩

theorem a4620 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4620 ⟨trivial, trivial, trivial, trivial⟩

theorem a4621 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0115.g4621 ⟨trivial, a4620, trivial, trivial⟩

theorem a4622 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4622 ⟨trivial, trivial, trivial, trivial⟩

theorem a4623 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4623 ⟨trivial, trivial, trivial, trivial⟩

theorem a4624 : GoodAt (mkPar 11 5) tab11 [0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0115.g4624 ⟨trivial, trivial, a4623, trivial⟩

theorem a4625 : GoodAt (mkPar 11 5) tab11 [1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4625 ⟨trivial, a4624, trivial⟩

theorem a4626 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0115.g4626 ⟨trivial, a4625, a4622, trivial⟩

theorem a4627 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4627 ⟨trivial, trivial, trivial, trivial⟩

theorem a4628 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0115.g4628 ⟨trivial, trivial, trivial, trivial⟩

theorem a4629 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0115.g4629 ⟨trivial, a4628, a4627, trivial⟩

theorem a4630 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4630 ⟨trivial, a4629, trivial⟩

theorem a4631 : GoodAt (mkPar 11 5) tab11 [4, 0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0115.g4631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4632 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0115.g4632 ⟨a4631, a4630, a4626, trivial, a4621, trivial⟩

theorem a4633 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0115.g4633 ⟨trivial, a4632, trivial⟩

theorem a4634 : GoodAt (mkPar 11 5) tab11 [5, 0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0115.g4634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4635 : GoodAt (mkPar 11 5) tab11 [0, 6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0115.g4635 ⟨a4634, a4633, trivial, trivial, trivial, a4619, trivial⟩

theorem a4636 : GoodAt (mkPar 11 5) tab11 [6, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0115.g4636 ⟨a4635, trivial⟩

theorem a4637 : GoodAt (mkPar 11 5) tab11 [0, 5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0115.g4637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4638 : GoodAt (mkPar 11 5) tab11 [5, 0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0115.g4638 ⟨a4637, trivial⟩

theorem a4639 : GoodAt (mkPar 11 5) tab11 [0, 0, 7, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block0115.g4639 ⟨a4638, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
