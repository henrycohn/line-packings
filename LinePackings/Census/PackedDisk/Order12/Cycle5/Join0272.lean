module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1088
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1089
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1090
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1091
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0271

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a43520 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1088.g43520 ⟨a43519, a43514, a43509, trivial, trivial, a43508, trivial⟩

theorem a43521 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1088.g43521 ⟨a43520, trivial, trivial⟩

theorem a43522 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1088.g43522 ⟨trivial, trivial, trivial⟩

theorem a43523 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43523 ⟨trivial, a43522, trivial⟩

theorem a43524 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1088.g43524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43525 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1088.g43525 ⟨a43524, a43523, trivial, trivial, trivial, trivial, trivial⟩

theorem a43526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1088.g43526 ⟨a43525, trivial, trivial⟩

theorem a43527 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43527 ⟨trivial, a43526, trivial⟩

theorem a43528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1088.g43528 ⟨trivial, trivial, trivial⟩

theorem a43529 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43529 ⟨trivial, a43528, trivial⟩

theorem a43530 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1088.g43530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43531 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1088.g43531 ⟨a43530, a43529, trivial, trivial⟩

theorem a43532 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1088.g43532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43533 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1088.g43533 ⟨trivial, trivial, trivial⟩

theorem a43534 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43534 ⟨trivial, a43533, trivial⟩

theorem a43535 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1088.g43535 ⟨trivial, a43534, trivial, trivial⟩

theorem a43536 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43536 ⟨trivial, a43535, trivial⟩

theorem a43537 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1088.g43537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43538 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1088.g43538 ⟨a43537, a43536, trivial, a43532, trivial, trivial, a43531, trivial⟩

theorem a43539 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1088.g43539 ⟨a43538, a43527, a43521, trivial⟩

theorem a43540 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1088.g43540 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43541 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1088.g43541 ⟨a43540, trivial, trivial⟩

theorem a43542 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1088.g43542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43543 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1088.g43543 ⟨a43542, a43541, trivial⟩

theorem a43544 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1088.g43544 ⟨trivial, trivial, a43543, trivial⟩

theorem a43545 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1088.g43545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43546 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1088.g43546 ⟨a43545, trivial, trivial, trivial⟩

theorem a43547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1088.g43547 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1088.g43548 ⟨a43547, a43546, trivial⟩

theorem a43549 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1088.g43549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43550 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1088.g43550 ⟨a43549, trivial, trivial, trivial, trivial⟩

theorem a43551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1088.g43551 ⟨a43550, a43548, trivial⟩

theorem a43552 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1088.g43552 ⟨trivial, trivial, trivial⟩

theorem a43553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1088.g43553 ⟨trivial, trivial, a43552, trivial⟩

theorem a43554 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1088.g43554 ⟨trivial, trivial, trivial⟩

theorem a43555 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43555 ⟨trivial, a43554, trivial⟩

theorem a43556 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1088.g43556 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43557 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1088.g43557 ⟨trivial, trivial, trivial⟩

theorem a43558 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1088.g43558 ⟨trivial, a43557, trivial⟩

theorem a43559 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 238 Block1088.g43559 ⟨trivial, trivial, trivial, a43558, trivial, trivial, trivial, a43556, trivial⟩

theorem a43560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1089.g43560 ⟨a43559, a43555, trivial, trivial, a43553, trivial⟩

theorem a43561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1089.g43561 ⟨a43560, a43551, trivial⟩

theorem a43562 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43562 ⟨trivial, a43561, trivial⟩

theorem a43563 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1089.g43563 ⟨trivial, trivial, trivial⟩

theorem a43564 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1089.g43564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43565 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1089.g43565 ⟨a43564, a43563, trivial⟩

theorem a43566 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1089.g43566 ⟨trivial, trivial, trivial⟩

theorem a43567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1089.g43567 ⟨trivial, trivial, trivial⟩

theorem a43568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43568 ⟨trivial, a43567, trivial⟩

theorem a43569 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43569 ⟨trivial, a43568, trivial⟩

theorem a43570 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1089.g43570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43571 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1089.g43571 ⟨a43570, a43569, a43566, trivial⟩

theorem a43572 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43572 ⟨trivial, a43571, trivial⟩

theorem a43573 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1089.g43573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43574 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43574 ⟨trivial, a43573, trivial⟩

theorem a43575 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1089.g43575 ⟨trivial, a43574, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43576 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1089.g43576 ⟨a43575, a43572, trivial, trivial, trivial, a43565, trivial⟩

theorem a43577 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1089.g43577 ⟨a43576, a43562, trivial, trivial⟩

theorem a43578 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1089.g43578 ⟨trivial, trivial, trivial⟩

theorem a43579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1089.g43579 ⟨trivial, trivial, trivial, trivial⟩

theorem a43580 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1089.g43580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43581 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1089.g43581 ⟨a43580, trivial, trivial, trivial, a43579, trivial⟩

theorem a43582 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1089.g43582 ⟨a43581, a43578, trivial⟩

theorem a43583 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43583 ⟨trivial, a43582, trivial⟩

theorem a43584 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1089.g43584 ⟨trivial, trivial, trivial⟩

theorem a43585 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1089.g43585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43586 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1089.g43586 ⟨a43585, a43584, trivial, trivial, trivial, trivial, trivial⟩

theorem a43587 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1089.g43587 ⟨a43586, a43583, trivial, trivial⟩

theorem a43588 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43588 ⟨trivial, a43587, trivial⟩

theorem a43589 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1089.g43589 ⟨trivial, trivial, trivial⟩

theorem a43590 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43590 ⟨trivial, a43589, trivial⟩

theorem a43591 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1089.g43591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43592 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1089.g43592 ⟨a43591, a43590, trivial, trivial, trivial⟩

theorem a43593 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1089.g43593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1089.g43594 ⟨a43593, trivial, trivial, trivial⟩

theorem a43595 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43595 ⟨trivial, a43594, trivial⟩

theorem a43596 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1089.g43596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43597 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1089.g43597 ⟨a43596, a43595, trivial, trivial, trivial⟩

theorem a43598 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1089.g43598 ⟨trivial, a43597, trivial⟩

theorem a43599 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1089.g43599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43600 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1090.g43600 ⟨a43599, a43598, trivial, trivial, trivial, a43592, trivial⟩

theorem a43601 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1090.g43601 ⟨a43600, a43588, a43577, trivial⟩

theorem a43602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1090.g43602 ⟨trivial, trivial, trivial, trivial⟩

theorem a43603 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1090.g43603 ⟨trivial, trivial, a43602, trivial⟩

theorem a43604 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43604 ⟨trivial, a43603, trivial⟩

theorem a43605 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1090.g43605 ⟨a43604, a43601, trivial⟩

theorem a43606 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1090.g43606 ⟨trivial, trivial, trivial, trivial⟩

theorem a43607 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43607 ⟨trivial, a43606, trivial⟩

theorem a43608 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43608 ⟨trivial, a43607, trivial⟩

theorem a43609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1090.g43609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1090.g43610 ⟨a43609, a43608, trivial⟩

theorem a43611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43611 ⟨trivial, a43610, trivial⟩

theorem a43612 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1090.g43612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43613 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1090.g43613 ⟨a43612, a43611, trivial, trivial⟩

theorem a43614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1090.g43614 ⟨trivial, trivial, trivial⟩

theorem a43615 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43615 ⟨trivial, a43614, trivial⟩

theorem a43616 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1090.g43616 ⟨trivial, a43615, trivial, trivial⟩

theorem a43617 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43617 ⟨trivial, a43616, trivial⟩

theorem a43618 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1090.g43618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43619 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1090.g43619 ⟨a43618, a43617, trivial, a43613, trivial⟩

theorem a43620 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1090.g43620 ⟨trivial, trivial, trivial, trivial⟩

theorem a43621 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1090.g43621 ⟨trivial, trivial, a43620, trivial⟩

theorem a43622 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1090.g43622 ⟨trivial, trivial, trivial⟩

theorem a43623 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43623 ⟨trivial, a43622, trivial⟩

theorem a43624 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1090.g43624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43625 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1090.g43625 ⟨a43624, a43623, trivial⟩

theorem a43626 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43626 ⟨trivial, a43625, trivial⟩

theorem a43627 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1090.g43627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43628 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1090.g43628 ⟨a43627, a43626, trivial, trivial, trivial⟩

theorem a43629 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1090.g43629 ⟨trivial, trivial, trivial, trivial⟩

theorem a43630 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1090.g43630 ⟨trivial, trivial, trivial⟩

theorem a43631 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43631 ⟨trivial, a43630, trivial⟩

theorem a43632 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1090.g43632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1090.g43633 ⟨a43632, a43631, a43629, trivial, trivial⟩

theorem a43634 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43634 ⟨trivial, a43633, trivial⟩

theorem a43635 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1090.g43635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43636 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1090.g43636 ⟨a43635, a43634, trivial, a43628, trivial⟩

theorem a43637 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1090.g43637 ⟨trivial, a43636, trivial⟩

theorem a43638 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1090.g43638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43639 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1090.g43639 ⟨trivial, trivial, trivial, trivial, a43638, trivial⟩

theorem a43640 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1091.g43640 ⟨trivial, trivial, trivial, trivial⟩

theorem a43641 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43641 ⟨trivial, a43640, trivial⟩

theorem a43642 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1091.g43642 ⟨trivial, a43641, trivial, trivial, trivial, trivial⟩

theorem a43643 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1091.g43643 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43644 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43644 ⟨trivial, a43643, trivial⟩

theorem a43645 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1091.g43645 ⟨trivial, a43644, trivial, trivial, a43642, trivial⟩

theorem a43646 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43646 ⟨trivial, a43645, trivial⟩

theorem a43647 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1091.g43647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43648 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block1091.g43648 ⟨a43647, a43646, trivial, trivial, trivial, trivial, trivial, trivial, a43639, trivial⟩

theorem a43649 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1091.g43649 ⟨a43648, a43637, a43621, trivial, trivial, trivial, trivial, a43619, trivial⟩

theorem a43650 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1091.g43650 ⟨a43649, a43605, a43544, trivial, trivial, a43539, trivial⟩

theorem a43651 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1091.g43651 ⟨a43650, a43503, a43414, trivial⟩

theorem a43652 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1091.g43652 ⟨trivial, trivial, trivial, trivial⟩

theorem a43653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1091.g43653 ⟨a43652, trivial, trivial⟩

theorem a43654 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43654 ⟨trivial, a43653, trivial⟩

theorem a43655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1091.g43655 ⟨trivial, trivial, trivial⟩

theorem a43656 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43656 ⟨trivial, a43655, trivial⟩

theorem a43657 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1091.g43657 ⟨trivial, trivial, trivial, trivial⟩

theorem a43658 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1091.g43658 ⟨trivial, trivial, a43657, trivial⟩

theorem a43659 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43659 ⟨trivial, a43658, trivial⟩

theorem a43660 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1091.g43660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43661 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1091.g43661 ⟨a43660, a43659, trivial, trivial, trivial, trivial, trivial⟩

theorem a43662 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1091.g43662 ⟨a43661, a43656, a43654, trivial⟩

theorem a43663 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43663 ⟨trivial, a43662, trivial⟩

theorem a43664 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1091.g43664 ⟨a43663, a43651, trivial⟩

theorem a43665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1091.g43665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43666 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1091.g43666 ⟨a43665, trivial, trivial⟩

theorem a43667 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43667 ⟨trivial, a43666, trivial⟩

theorem a43668 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1091.g43668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43669 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1091.g43669 ⟨a43668, a43667, trivial⟩

theorem a43670 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43670 ⟨trivial, a43669, trivial⟩

theorem a43671 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1091.g43671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1091.g43672 ⟨a43671, a43670, trivial, trivial, trivial⟩

theorem a43673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1091.g43673 ⟨a43672, trivial, trivial⟩

theorem a43674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1091.g43674 ⟨trivial, trivial, trivial, trivial⟩

theorem a43675 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1091.g43675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43676 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1091.g43676 ⟨a43675, trivial, trivial⟩

theorem a43677 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1091.g43677 ⟨trivial, a43676, trivial⟩

theorem a43678 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1091.g43678 ⟨trivial, trivial, a43677, trivial⟩

theorem a43679 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1091.g43679 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
