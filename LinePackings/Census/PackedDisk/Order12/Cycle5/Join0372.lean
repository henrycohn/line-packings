module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1488
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1489
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1490
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1491
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0371

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a59520 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1488.g59520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1488.g59521 ⟨a59520, trivial, trivial⟩

theorem a59522 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1488.g59522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1488.g59523 ⟨a59522, trivial, trivial, trivial, a59521, trivial⟩

theorem a59524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1488.g59524 ⟨a59523, a59519, trivial⟩

theorem a59525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1488.g59525 ⟨trivial, trivial, trivial, trivial⟩

theorem a59526 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1488.g59526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59527 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1488.g59527 ⟨a59526, trivial, trivial, trivial, a59525, trivial⟩

theorem a59528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1488.g59528 ⟨a59527, a59524, trivial⟩

theorem a59529 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59529 ⟨trivial, a59528, trivial⟩

theorem a59530 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1488.g59530 ⟨trivial, trivial, trivial⟩

theorem a59531 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1488.g59531 ⟨trivial, trivial, a59530, trivial⟩

theorem a59532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1488.g59532 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1488.g59533 ⟨a59532, trivial, trivial⟩

theorem a59534 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1488.g59534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1488.g59535 ⟨a59534, trivial, trivial⟩

theorem a59536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59536 ⟨trivial, a59535, trivial⟩

theorem a59537 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1488.g59537 ⟨trivial, a59536, a59533, trivial⟩

theorem a59538 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1488.g59538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59539 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1488.g59539 ⟨a59538, trivial, a59537, trivial⟩

theorem a59540 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59540 ⟨trivial, a59539, trivial⟩

theorem a59541 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1488.g59541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59542 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1488.g59542 ⟨a59541, a59540, trivial, trivial, trivial, a59531, trivial⟩

theorem a59543 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1488.g59543 ⟨a59542, a59529, trivial, trivial⟩

theorem a59544 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59544 ⟨trivial, a59543, trivial⟩

theorem a59545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1488.g59545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59546 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1488.g59546 ⟨a59545, trivial, trivial⟩

theorem a59547 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59547 ⟨trivial, a59546, trivial⟩

theorem a59548 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1488.g59548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59549 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1488.g59549 ⟨a59548, trivial, a59547, trivial⟩

theorem a59550 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59550 ⟨trivial, a59549, trivial⟩

theorem a59551 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1488.g59551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59552 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1488.g59552 ⟨a59551, a59550, trivial, trivial, trivial⟩

theorem a59553 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1488.g59553 ⟨trivial, trivial, trivial, trivial⟩

theorem a59554 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1488.g59554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59555 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1488.g59555 ⟨a59554, a59553, trivial, trivial⟩

theorem a59556 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1488.g59556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1488.g59557 ⟨a59556, trivial, a59555, trivial⟩

theorem a59558 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1488.g59558 ⟨trivial, a59557, trivial⟩

theorem a59559 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1488.g59559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59560 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59560 ⟨trivial, a59559, trivial⟩

theorem a59561 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1489.g59561 ⟨trivial, a59560, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59562 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1489.g59562 ⟨a59561, a59558, trivial, trivial, trivial⟩

theorem a59563 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1489.g59563 ⟨a59562, trivial⟩

theorem a59564 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1489.g59564 ⟨trivial, a59563, trivial, trivial⟩

theorem a59565 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1489.g59565 ⟨trivial, trivial, trivial, trivial⟩

theorem a59566 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1489.g59566 ⟨trivial, a59565, trivial, trivial, trivial, trivial⟩

theorem a59567 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1489.g59567 ⟨a59566, trivial, trivial⟩

theorem a59568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1489.g59568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1489.g59569 ⟨a59568, a59567, trivial⟩

theorem a59570 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1489.g59570 ⟨trivial, trivial, trivial, trivial⟩

theorem a59571 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 55 Block1489.g59571 ⟨trivial, trivial, a59570, trivial, trivial, trivial, trivial⟩

theorem a59572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1489.g59572 ⟨a59571, trivial, a59569, trivial⟩

theorem a59573 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59573 ⟨trivial, a59572, trivial⟩

theorem a59574 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1489.g59574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59575 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59575 ⟨trivial, a59574, trivial⟩

theorem a59576 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1489.g59576 ⟨trivial, a59575, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59577 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1489.g59577 ⟨a59576, a59573, trivial, trivial, trivial⟩

theorem a59578 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59578 ⟨trivial, a59577, trivial⟩

theorem a59579 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1489.g59579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1489.g59580 ⟨trivial, trivial, trivial, trivial⟩

theorem a59581 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1489.g59581 ⟨trivial, a59580, trivial, trivial⟩

theorem a59582 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1489.g59582 ⟨trivial, trivial, trivial, a59581, trivial⟩

theorem a59583 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59583 ⟨trivial, a59582, trivial⟩

theorem a59584 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1489.g59584 ⟨trivial, a59583, trivial, trivial, trivial, trivial⟩

theorem a59585 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1489.g59585 ⟨a59584, trivial⟩

theorem a59586 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1489.g59586 ⟨trivial, a59585, trivial, trivial, trivial, trivial, a59579, trivial⟩

theorem a59587 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1489.g59587 ⟨a59586, a59578, trivial, a59564, trivial, trivial, a59552, trivial⟩

theorem a59588 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1489.g59588 ⟨a59587, a59544, trivial, trivial, trivial, a59507, trivial⟩

theorem a59589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1489.g59589 ⟨a59588, a59486, trivial, trivial, a59453, trivial⟩

theorem a59590 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1489.g59590 ⟨a59589, a59388, trivial⟩

theorem a59591 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1489.g59591 ⟨trivial, trivial, trivial⟩

theorem a59592 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59592 ⟨trivial, a59591, trivial⟩

theorem a59593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1489.g59593 ⟨trivial, a59592, trivial, trivial, trivial, trivial⟩

theorem a59594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1489.g59594 ⟨a59593, trivial, trivial⟩

theorem a59595 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1489.g59595 ⟨trivial, a59594, trivial⟩

theorem a59596 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1489.g59596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59597 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1489.g59597 ⟨a59596, a59595, trivial⟩

theorem a59598 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1489.g59598 ⟨trivial, trivial, trivial, trivial⟩

theorem a59599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1489.g59599 ⟨trivial, trivial, trivial, trivial⟩

theorem a59600 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59600 ⟨trivial, a59599, trivial⟩

theorem a59601 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1490.g59601 ⟨trivial, a59600, trivial, trivial⟩

theorem a59602 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59602 ⟨trivial, a59601, trivial⟩

theorem a59603 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59603 ⟨trivial, a59602, trivial⟩

theorem a59604 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1490.g59604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59605 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1490.g59605 ⟨trivial, trivial, a59604, trivial⟩

theorem a59606 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59606 ⟨trivial, a59605, trivial⟩

theorem a59607 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1490.g59607 ⟨trivial, a59606, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59608 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1490.g59608 ⟨a59607, a59603, trivial, trivial, trivial, a59598, trivial⟩

theorem a59609 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1490.g59609 ⟨a59608, trivial, trivial, a59597, trivial⟩

theorem a59610 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1490.g59610 ⟨a59609, trivial, trivial⟩

theorem a59611 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1490.g59611 ⟨trivial, trivial, trivial⟩

theorem a59612 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59612 ⟨trivial, a59611, trivial⟩

theorem a59613 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59613 ⟨trivial, a59612, trivial⟩

theorem a59614 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1490.g59614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1490.g59615 ⟨a59614, a59613, trivial, trivial⟩

theorem a59616 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1490.g59616 ⟨trivial, trivial, trivial⟩

theorem a59617 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1490.g59617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59618 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1490.g59618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59619 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 62 Block1490.g59619 ⟨a59618, trivial, trivial, trivial, trivial, trivial, a59617, trivial⟩

theorem a59620 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1490.g59620 ⟨a59619, a59616, trivial, trivial, a59615, trivial⟩

theorem a59621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1490.g59621 ⟨a59620, a59610, trivial⟩

theorem a59622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1490.g59622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1490.g59623 ⟨a59622, trivial, trivial⟩

theorem a59624 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59624 ⟨trivial, a59623, trivial⟩

theorem a59625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59625 ⟨trivial, a59624, trivial⟩

theorem a59626 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1490.g59626 ⟨trivial, trivial, trivial⟩

theorem a59627 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59627 ⟨trivial, a59626, trivial⟩

theorem a59628 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1490.g59628 ⟨trivial, trivial, trivial, trivial⟩

theorem a59629 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1490.g59629 ⟨trivial, a59628, trivial⟩

theorem a59630 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1490.g59630 ⟨trivial, a59629, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1490.g59631 ⟨a59630, a59627, trivial, trivial, a59625, trivial⟩

theorem a59632 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1490.g59632 ⟨a59631, trivial, trivial⟩

theorem a59633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1490.g59633 ⟨trivial, trivial, trivial, trivial⟩

theorem a59634 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1490.g59634 ⟨trivial, trivial, trivial, trivial, trivial, a59633, trivial⟩

theorem a59635 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1490.g59635 ⟨a59634, trivial, a59632, trivial⟩

theorem a59636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1490.g59636 ⟨trivial, trivial, trivial, trivial⟩

theorem a59637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1490.g59637 ⟨a59636, trivial⟩

theorem a59638 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1490.g59638 ⟨a59637, trivial⟩

theorem a59639 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1490.g59639 ⟨a59638, trivial, trivial⟩

theorem a59640 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1491.g59640 ⟨trivial, trivial, trivial, trivial⟩

theorem a59641 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59641 ⟨trivial, a59640, trivial⟩

theorem a59642 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1491.g59642 ⟨a59641, trivial⟩

theorem a59643 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1491.g59643 ⟨trivial, a59642, trivial, trivial⟩

theorem a59644 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1491.g59644 ⟨a59643, a59639, trivial⟩

theorem a59645 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1491.g59645 ⟨trivial, trivial, trivial, trivial⟩

theorem a59646 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59646 ⟨trivial, a59645, trivial⟩

theorem a59647 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1491.g59647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59648 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1491.g59648 ⟨a59647, a59646, trivial⟩

theorem a59649 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1491.g59649 ⟨trivial, trivial, trivial⟩

theorem a59650 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1491.g59650 ⟨trivial, trivial, trivial, trivial⟩

theorem a59651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59651 ⟨trivial, a59650, trivial⟩

theorem a59652 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59652 ⟨trivial, a59651, trivial⟩

theorem a59653 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1491.g59653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59654 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1491.g59654 ⟨a59653, a59652, a59649, trivial⟩

theorem a59655 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59655 ⟨trivial, a59654, trivial⟩

theorem a59656 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1491.g59656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59657 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59657 ⟨trivial, a59656, trivial⟩

theorem a59658 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1491.g59658 ⟨trivial, a59657, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59659 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1491.g59659 ⟨a59658, a59655, trivial, trivial, a59648, trivial⟩

theorem a59660 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1491.g59660 ⟨a59659, trivial, trivial⟩

theorem a59661 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1491.g59661 ⟨trivial, trivial, trivial⟩

theorem a59662 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59662 ⟨trivial, a59661, trivial⟩

theorem a59663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1491.g59663 ⟨trivial, a59662, trivial, trivial⟩

theorem a59664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1491.g59664 ⟨trivial, trivial, trivial, trivial⟩

theorem a59665 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59665 ⟨trivial, a59664, trivial⟩

theorem a59666 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1491.g59666 ⟨trivial, a59665, trivial, trivial⟩

theorem a59667 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59667 ⟨trivial, a59666, trivial⟩

theorem a59668 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1491.g59668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59669 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1491.g59669 ⟨a59668, a59667, trivial, trivial, a59663, trivial⟩

theorem a59670 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1491.g59670 ⟨a59669, a59660, trivial⟩

theorem a59671 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59671 ⟨trivial, a59670, trivial⟩

theorem a59672 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1491.g59672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1491.g59673 ⟨a59672, trivial, trivial, trivial⟩

theorem a59674 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59674 ⟨trivial, a59673, trivial⟩

theorem a59675 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59675 ⟨trivial, a59674, trivial⟩

theorem a59676 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1491.g59676 ⟨trivial, a59675, trivial⟩

theorem a59677 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1491.g59677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59678 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1491.g59678 ⟨a59677, a59676, trivial, trivial⟩

theorem a59679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1491.g59679 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
