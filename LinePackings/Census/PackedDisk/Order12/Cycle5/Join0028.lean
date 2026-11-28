module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0112
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0113
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0114
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0115
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0027

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a4480 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4480 ⟨trivial, trivial, trivial, trivial⟩

theorem a4481 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4481 ⟨trivial, trivial, trivial, trivial⟩

theorem a4482 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0112.g4482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4483 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 79 Block0112.g4483 ⟨a4482, trivial, a4481, a4480, trivial, trivial, trivial, trivial, trivial⟩

theorem a4484 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0112.g4484 ⟨a4483, trivial, trivial, trivial⟩

theorem a4485 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4485 ⟨trivial, a4484, trivial⟩

theorem a4486 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0112.g4486 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4487 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4487 ⟨trivial, a4486, trivial⟩

theorem a4488 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 383 Block0112.g4488 ⟨trivial, a4487, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4489 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0112.g4489 ⟨a4488, a4485, trivial, trivial, trivial⟩

theorem a4490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0112.g4490 ⟨trivial, trivial, trivial⟩

theorem a4491 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0112.g4491 ⟨trivial, trivial, trivial⟩

theorem a4492 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4492 ⟨trivial, a4491, trivial⟩

theorem a4493 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0112.g4493 ⟨trivial, a4492, a4490, trivial⟩

theorem a4494 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0112.g4494 ⟨trivial, trivial, trivial, trivial⟩

theorem a4495 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 223 Block0112.g4495 ⟨trivial, trivial, a4494, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4496 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0112.g4496 ⟨a4495, trivial, a4493, trivial, trivial⟩

theorem a4497 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4497 ⟨trivial, a4496, trivial⟩

theorem a4498 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0112.g4498 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4499 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0112.g4499 ⟨a4498, a4497, trivial, trivial, trivial⟩

theorem a4500 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4500 ⟨trivial, a4499, trivial⟩

theorem a4501 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4501 ⟨trivial, a4500, trivial⟩

theorem a4502 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0112.g4502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4503 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0112.g4503 ⟨a4502, trivial, trivial, trivial⟩

theorem a4504 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4504 ⟨trivial, a4503, trivial⟩

theorem a4505 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0112.g4505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4506 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0112.g4506 ⟨a4505, a4504, trivial, trivial, trivial⟩

theorem a4507 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4507 ⟨trivial, a4506, trivial⟩

theorem a4508 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0112.g4508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4509 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0112.g4509 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4510 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4510 ⟨trivial, a4509, trivial⟩

theorem a4511 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0112.g4511 ⟨trivial, a4510, trivial, trivial, trivial, trivial⟩

theorem a4512 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4512 ⟨trivial, a4511, trivial⟩

theorem a4513 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4513 ⟨trivial, a4512, trivial⟩

theorem a4514 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0112.g4514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4515 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0112.g4515 ⟨trivial, a4514, trivial⟩

theorem a4516 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 158 Block0112.g4516 ⟨trivial, a4515, a4513, trivial, trivial, trivial, trivial, a4508, trivial⟩

theorem a4517 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0112.g4517 ⟨a4516, a4507, a4501, trivial, trivial, trivial, a4489, trivial⟩

theorem a4518 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0112.g4518 ⟨a4517, a4479, trivial, trivial, a4442, trivial⟩

theorem a4519 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0112.g4519 ⟨a4518, a4378, trivial⟩

theorem a4520 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0113.g4520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0113.g4521 ⟨a4520, trivial, trivial⟩

theorem a4522 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0113.g4522 ⟨trivial, trivial, trivial⟩

theorem a4523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4523 ⟨trivial, a4522, trivial⟩

theorem a4524 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0113.g4524 ⟨trivial, a4523, trivial, trivial⟩

theorem a4525 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4525 ⟨trivial, a4524, trivial⟩

theorem a4526 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4526 ⟨trivial, a4525, trivial⟩

theorem a4527 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0113.g4527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4528 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0113.g4528 ⟨a4527, trivial, trivial⟩

theorem a4529 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0113.g4529 ⟨a4528, trivial⟩

theorem a4530 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0113.g4530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4531 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0113.g4531 ⟨a4530, a4529, a4526, trivial, trivial, a4521, trivial⟩

theorem a4532 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0113.g4532 ⟨a4531, trivial, trivial⟩

theorem a4533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4533 ⟨trivial, trivial, trivial, trivial⟩

theorem a4534 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0113.g4534 ⟨trivial, trivial, trivial, trivial, a4533, trivial⟩

theorem a4535 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0113.g4535 ⟨a4534, a4532, trivial⟩

theorem a4536 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4536 ⟨trivial, a4535, trivial⟩

theorem a4537 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0113.g4537 ⟨a4536, a4519, trivial⟩

theorem a4538 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4538 ⟨trivial, trivial, trivial, trivial⟩

theorem a4539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4539 ⟨trivial, trivial, a4538, trivial⟩

theorem a4540 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4540 ⟨trivial, trivial, trivial, trivial⟩

theorem a4541 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0113.g4541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4542 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4542 ⟨trivial, trivial, trivial, trivial⟩

theorem a4543 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0113.g4543 ⟨trivial, trivial, a4542, trivial⟩

theorem a4544 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4544 ⟨trivial, a4543, trivial⟩

theorem a4545 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4545 ⟨trivial, a4544, trivial⟩

theorem a4546 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0113.g4546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4547 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0113.g4547 ⟨a4546, a4545, a4541, a4540, trivial, trivial, a4539, trivial⟩

theorem a4548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0113.g4548 ⟨a4547, trivial, trivial⟩

theorem a4549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0113.g4549 ⟨trivial, trivial, trivial⟩

theorem a4550 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4550 ⟨trivial, a4549, trivial⟩

theorem a4551 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0113.g4551 ⟨trivial, a4550, trivial, trivial⟩

theorem a4552 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0113.g4552 ⟨trivial, trivial, trivial, trivial⟩

theorem a4553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4553 ⟨trivial, a4552, trivial⟩

theorem a4554 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4554 ⟨trivial, a4553, trivial⟩

theorem a4555 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0113.g4555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0113.g4556 ⟨a4555, a4554, trivial, trivial⟩

theorem a4557 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0113.g4557 ⟨trivial, a4556, trivial⟩

theorem a4558 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0113.g4558 ⟨trivial, a4557, trivial, a4551, trivial⟩

theorem a4559 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0113.g4559 ⟨trivial, trivial, trivial⟩

theorem a4560 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4560 ⟨trivial, a4559, trivial⟩

theorem a4561 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0114.g4561 ⟨trivial, a4560, trivial, trivial⟩

theorem a4562 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4562 ⟨trivial, a4561, trivial⟩

theorem a4563 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0114.g4563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4564 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0114.g4564 ⟨a4563, a4562, trivial, a4558, trivial⟩

theorem a4565 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0114.g4565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4566 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0114.g4566 ⟨a4565, trivial, trivial⟩

theorem a4567 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4567 ⟨trivial, trivial, trivial⟩

theorem a4568 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4568 ⟨trivial, a4567, trivial⟩

theorem a4569 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0114.g4569 ⟨trivial, a4568, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4570 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0114.g4570 ⟨a4569, trivial, trivial⟩

theorem a4571 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4571 ⟨trivial, a4570, trivial⟩

theorem a4572 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0114.g4572 ⟨trivial, a4571, trivial, a4566, trivial⟩

theorem a4573 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4573 ⟨trivial, trivial, trivial, trivial⟩

theorem a4574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0114.g4574 ⟨trivial, trivial, a4573, trivial⟩

theorem a4575 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4575 ⟨trivial, trivial, trivial, trivial⟩

theorem a4576 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4576 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4577 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4577 ⟨trivial, trivial, trivial, trivial⟩

theorem a4578 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0114.g4578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4579 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0114.g4579 ⟨a4578, a4577, trivial⟩

theorem a4580 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4580 ⟨trivial, a4579, trivial⟩

theorem a4581 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4581 ⟨trivial, trivial, trivial, trivial⟩

theorem a4582 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4582 ⟨trivial, trivial, trivial⟩

theorem a4583 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0114.g4583 ⟨a4582, trivial⟩

theorem a4584 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0114.g4584 ⟨a4583, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a4581, trivial⟩

theorem a4585 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0114.g4585 ⟨a4584, a4580, a4576, a4575, trivial, trivial, a4574, trivial⟩

theorem a4586 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0114.g4586 ⟨a4585, trivial, trivial⟩

theorem a4587 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4587 ⟨trivial, a4586, trivial⟩

theorem a4588 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0114.g4588 ⟨trivial, trivial, trivial⟩

theorem a4589 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0114.g4589 ⟨trivial, a4588, trivial, trivial⟩

theorem a4590 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0114.g4590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4591 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0114.g4591 ⟨a4590, trivial⟩

theorem a4592 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0114.g4592 ⟨trivial, a4591, trivial, trivial, trivial⟩

theorem a4593 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0114.g4593 ⟨trivial, trivial, trivial, a4592, trivial⟩

theorem a4594 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4594 ⟨trivial, trivial, trivial, trivial⟩

theorem a4595 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4595 ⟨trivial, a4594, trivial⟩

theorem a4596 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0114.g4596 ⟨trivial, a4595, trivial, trivial, trivial⟩

theorem a4597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0114.g4597 ⟨trivial, trivial, trivial, trivial⟩

theorem a4598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4598 ⟨trivial, a4597, trivial⟩

theorem a4599 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0114.g4599 ⟨trivial, a4598, trivial⟩

theorem a4600 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4601 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0115.g4601 ⟨a4600, a4599, trivial, trivial⟩

theorem a4602 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4602 ⟨trivial, a4601, trivial⟩

theorem a4603 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 334 Block0115.g4603 ⟨trivial, a4602, trivial, a4596, a4593, trivial, trivial, trivial, a4589, trivial⟩

theorem a4604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0115.g4604 ⟨a4603, a4587, a4572, a4564, trivial, trivial, a4548, trivial⟩

theorem a4605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0115.g4605 ⟨a4604, trivial, trivial⟩

theorem a4606 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4606 ⟨trivial, trivial, trivial, trivial⟩

theorem a4607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4607 ⟨trivial, trivial, a4606, trivial⟩

theorem a4608 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0115.g4608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4609 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 62 Block0115.g4609 ⟨a4608, trivial, trivial, trivial, trivial, trivial, a4607, trivial⟩

theorem a4610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0115.g4610 ⟨a4609, trivial, trivial, trivial⟩

theorem a4611 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4611 ⟨trivial, trivial, trivial, trivial⟩

theorem a4612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4612 ⟨trivial, a4611, trivial⟩

theorem a4613 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4613 ⟨trivial, a4612, trivial⟩

theorem a4614 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0115.g4615 ⟨a4614, a4613, trivial, trivial⟩

theorem a4616 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4616 ⟨trivial, a4615, trivial⟩

theorem a4617 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0115.g4617 ⟨trivial, a4616, trivial, trivial⟩

theorem a4618 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4618 ⟨trivial, trivial, a4617, trivial⟩

theorem a4619 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0115.g4619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4620 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0115.g4620 ⟨a4619, trivial, trivial⟩

theorem a4621 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4621 ⟨trivial, a4620, trivial⟩

theorem a4622 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0115.g4622 ⟨trivial, a4621, trivial, trivial⟩

theorem a4623 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4623 ⟨trivial, trivial, trivial, trivial⟩

theorem a4624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4624 ⟨trivial, trivial, a4623, trivial⟩

theorem a4625 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4625 ⟨trivial, trivial, trivial, trivial⟩

theorem a4626 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0115.g4626 ⟨trivial, trivial, trivial, trivial⟩

theorem a4627 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4627 ⟨trivial, a4626, trivial⟩

theorem a4628 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4628 ⟨trivial, a4627, trivial⟩

theorem a4629 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0115.g4629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4630 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0115.g4630 ⟨a4629, a4628, a4625, trivial, trivial, trivial, a4624, trivial⟩

theorem a4631 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0115.g4631 ⟨a4630, trivial, trivial⟩

theorem a4632 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4632 ⟨trivial, a4631, trivial⟩

theorem a4633 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0115.g4634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4635 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4635 ⟨trivial, a4634, trivial⟩

theorem a4636 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0115.g4636 ⟨trivial, a4635, trivial, trivial⟩

theorem a4637 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0115.g4637 ⟨trivial, trivial, a4636, trivial⟩

theorem a4638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0115.g4638 ⟨trivial, trivial, trivial⟩

theorem a4639 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 2, 0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0115.g4639 ⟨trivial, a4638, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
