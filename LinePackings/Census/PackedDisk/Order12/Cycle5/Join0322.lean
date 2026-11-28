module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1288
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1289
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1290
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1291
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0321

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a51520 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51520 ⟨trivial, a51519, trivial⟩

theorem a51521 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51521 ⟨trivial, a51520, trivial⟩

theorem a51522 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1288.g51522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51523 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 15 Block1288.g51523 ⟨a51522, a51521, a51518, trivial, trivial, trivial, trivial, trivial⟩

theorem a51524 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1288.g51524 ⟨a51523, trivial, trivial, a51514, trivial⟩

theorem a51525 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1288.g51525 ⟨a51524, a51513, trivial⟩

theorem a51526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1288.g51526 ⟨trivial, trivial, trivial, trivial⟩

theorem a51527 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1288.g51527 ⟨trivial, trivial, trivial⟩

theorem a51528 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51528 ⟨trivial, a51527, trivial⟩

theorem a51529 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1288.g51529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51530 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1288.g51530 ⟨a51529, a51528, trivial, trivial, a51526, trivial⟩

theorem a51531 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1288.g51531 ⟨a51530, a51525, trivial⟩

theorem a51532 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1288.g51532 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51533 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51533 ⟨trivial, a51532, trivial⟩

theorem a51534 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1288.g51534 ⟨a51533, trivial⟩

theorem a51535 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1288.g51535 ⟨trivial, a51534, trivial, trivial, trivial, trivial⟩

theorem a51536 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1288.g51536 ⟨a51535, trivial, trivial, trivial⟩

theorem a51537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1288.g51537 ⟨a51536, trivial, trivial⟩

theorem a51538 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1288.g51538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51539 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51539 ⟨trivial, a51538, trivial⟩

theorem a51540 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1288.g51540 ⟨trivial, a51539, trivial, trivial, trivial, trivial, trivial⟩

theorem a51541 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1288.g51541 ⟨a51540, trivial, trivial, trivial⟩

theorem a51542 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1288.g51542 ⟨a51541, a51537, trivial⟩

theorem a51543 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1288.g51543 ⟨trivial, trivial, trivial, trivial⟩

theorem a51544 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51544 ⟨trivial, a51543, trivial⟩

theorem a51545 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1288.g51545 ⟨trivial, a51544, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1288.g51546 ⟨a51545, trivial, trivial, trivial, trivial⟩

theorem a51547 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1288.g51547 ⟨a51546, a51542, trivial⟩

theorem a51548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1288.g51548 ⟨trivial, trivial, trivial, trivial⟩

theorem a51549 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1288.g51549 ⟨trivial, trivial, trivial⟩

theorem a51550 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51550 ⟨trivial, a51549, trivial⟩

theorem a51551 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1288.g51551 ⟨trivial, a51550, trivial, trivial, a51548, trivial⟩

theorem a51552 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1288.g51552 ⟨a51551, a51547, trivial⟩

theorem a51553 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51553 ⟨trivial, a51552, trivial⟩

theorem a51554 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1288.g51554 ⟨trivial, trivial, trivial⟩

theorem a51555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1288.g51555 ⟨trivial, trivial, trivial⟩

theorem a51556 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51556 ⟨trivial, a51555, trivial⟩

theorem a51557 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1288.g51557 ⟨trivial, a51556, a51554, trivial⟩

theorem a51558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1288.g51558 ⟨trivial, trivial, trivial⟩

theorem a51559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1288.g51559 ⟨trivial, a51558, trivial⟩

theorem a51560 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1289.g51560 ⟨trivial, a51559, trivial, trivial⟩

theorem a51561 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51561 ⟨trivial, a51560, trivial⟩

theorem a51562 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1289.g51562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51563 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1289.g51563 ⟨a51562, trivial, trivial, trivial⟩

theorem a51564 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1289.g51564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1289.g51565 ⟨a51564, a51563, trivial⟩

theorem a51566 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51566 ⟨trivial, a51565, trivial⟩

theorem a51567 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1289.g51567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51568 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1289.g51568 ⟨a51567, a51566, trivial, trivial⟩

theorem a51569 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51569 ⟨trivial, a51568, trivial⟩

theorem a51570 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51570 ⟨trivial, a51569, trivial⟩

theorem a51571 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1289.g51571 ⟨trivial, a51570, a51561, trivial⟩

theorem a51572 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1289.g51572 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51573 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1289.g51573 ⟨a51572, trivial, trivial⟩

theorem a51574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1289.g51574 ⟨trivial, trivial, trivial⟩

theorem a51575 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51575 ⟨trivial, a51574, trivial⟩

theorem a51576 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1289.g51576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51577 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1289.g51577 ⟨a51576, a51575, a51573, trivial⟩

theorem a51578 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51578 ⟨trivial, a51577, trivial⟩

theorem a51579 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1289.g51579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51580 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1289.g51580 ⟨trivial, trivial, trivial, trivial⟩

theorem a51581 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1289.g51581 ⟨a51580, trivial⟩

theorem a51582 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1289.g51582 ⟨trivial, trivial, trivial, trivial⟩

theorem a51583 : GoodAt (mkPar 12 5) tab12 [2, 3, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1289.g51583 ⟨a51582, trivial⟩

theorem a51584 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1289.g51584 ⟨trivial, a51583, a51581, trivial, trivial⟩

theorem a51585 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1289.g51585 ⟨trivial, trivial, trivial, trivial⟩

theorem a51586 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1289.g51586 ⟨trivial, trivial, trivial, trivial⟩

theorem a51587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1289.g51587 ⟨trivial, a51586, trivial, trivial⟩

theorem a51588 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51588 ⟨trivial, a51587, trivial⟩

theorem a51589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1289.g51589 ⟨trivial, a51588, trivial, trivial, trivial⟩

theorem a51590 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1289.g51590 ⟨trivial, trivial, trivial, trivial⟩

theorem a51591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51591 ⟨trivial, a51590, trivial⟩

theorem a51592 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51592 ⟨trivial, a51591, trivial⟩

theorem a51593 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1289.g51593 ⟨trivial, trivial, trivial, trivial⟩

theorem a51594 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51594 ⟨trivial, a51593, trivial⟩

theorem a51595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1289.g51595 ⟨trivial, a51594, a51592, trivial, trivial⟩

theorem a51596 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1289.g51596 ⟨trivial, a51595, trivial⟩

theorem a51597 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1289.g51597 ⟨trivial, a51596, a51589, trivial⟩

theorem a51598 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1289.g51598 ⟨a51597, trivial⟩

theorem a51599 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1289.g51599 ⟨trivial, a51598, a51585, trivial⟩

theorem a51600 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1290.g51600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51601 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51601 ⟨trivial, a51600, trivial⟩

theorem a51602 : GoodAt (mkPar 12 5) tab12 [7, 5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1290.g51602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51603 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block1290.g51603 ⟨a51602, a51601, a51599, trivial, a51584, trivial, trivial, a51579, trivial⟩

theorem a51604 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1290.g51604 ⟨a51603, a51578, a51571, trivial, trivial, a51557, trivial⟩

theorem a51605 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1290.g51605 ⟨a51604, a51553, trivial, trivial, a51531, trivial⟩

theorem a51606 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1290.g51606 ⟨a51605, a51505, trivial⟩

theorem a51607 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1290.g51607 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51608 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1290.g51608 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51609 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51609 ⟨trivial, a51608, trivial⟩

theorem a51610 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1290.g51610 ⟨trivial, a51609, a51607, trivial⟩

theorem a51611 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1290.g51611 ⟨trivial, trivial, a51610, trivial⟩

theorem a51612 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1290.g51612 ⟨a51611, trivial⟩

theorem a51613 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1290.g51613 ⟨a51612, trivial, trivial, trivial⟩

theorem a51614 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1290.g51614 ⟨a51613, trivial, trivial⟩

theorem a51615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1290.g51615 ⟨a51614, trivial⟩

theorem a51616 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1290.g51616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51617 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1290.g51617 ⟨a51616, trivial, trivial⟩

theorem a51618 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1290.g51618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51619 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1290.g51619 ⟨a51618, trivial, trivial, trivial⟩

theorem a51620 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1290.g51620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51621 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1290.g51621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a51620, trivial⟩

theorem a51622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1290.g51622 ⟨a51621, trivial, trivial, a51619, trivial⟩

theorem a51623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51623 ⟨trivial, a51622, trivial⟩

theorem a51624 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1290.g51624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51625 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1290.g51625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51626 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51626 ⟨trivial, a51625, trivial⟩

theorem a51627 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1290.g51627 ⟨trivial, a51626, trivial, trivial, trivial, trivial, a51624, trivial⟩

theorem a51628 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1290.g51628 ⟨a51627, a51623, trivial, trivial⟩

theorem a51629 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1290.g51629 ⟨a51628, trivial⟩

theorem a51630 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51630 ⟨trivial, a51629, trivial⟩

theorem a51631 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1290.g51631 ⟨trivial, trivial, trivial⟩

theorem a51632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1290.g51632 ⟨trivial, trivial, a51631, trivial⟩

theorem a51633 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51633 ⟨trivial, a51632, trivial⟩

theorem a51634 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1290.g51634 ⟨trivial, a51633, trivial, trivial⟩

theorem a51635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1290.g51635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51636 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1290.g51636 ⟨trivial, a51635, trivial⟩

theorem a51637 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1290.g51637 ⟨trivial, a51636, trivial, trivial⟩

theorem a51638 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1290.g51638 ⟨a51637, trivial⟩

theorem a51639 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1290.g51639 ⟨trivial, a51638, trivial, trivial, trivial, a51634, trivial⟩

theorem a51640 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1291.g51640 ⟨a51639, a51630, trivial, trivial, a51617, trivial⟩

theorem a51641 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1291.g51641 ⟨a51640, trivial, trivial⟩

theorem a51642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1291.g51642 ⟨a51641, a51615, trivial⟩

theorem a51643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1291.g51643 ⟨trivial, trivial, trivial⟩

theorem a51644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1291.g51644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51645 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51645 ⟨trivial, a51644, trivial⟩

theorem a51646 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1291.g51646 ⟨trivial, a51645, trivial, trivial, trivial⟩

theorem a51647 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1291.g51647 ⟨a51646, trivial⟩

theorem a51648 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51648 ⟨trivial, a51647, trivial⟩

theorem a51649 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1291.g51649 ⟨trivial, trivial, a51648, trivial, trivial, trivial, trivial, trivial⟩

theorem a51650 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1291.g51650 ⟨a51649, trivial, trivial, trivial, trivial, trivial⟩

theorem a51651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1291.g51651 ⟨a51650, trivial, trivial, a51643, trivial⟩

theorem a51652 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1291.g51652 ⟨a51651, a51642, trivial⟩

theorem a51653 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1291.g51653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1291.g51654 ⟨a51653, trivial, trivial, trivial⟩

theorem a51655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1291.g51655 ⟨a51654, trivial, trivial⟩

theorem a51656 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1291.g51656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51657 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1291.g51657 ⟨a51656, trivial, trivial, trivial, trivial, trivial⟩

theorem a51658 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1291.g51658 ⟨a51657, a51655, trivial⟩

theorem a51659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1291.g51659 ⟨trivial, trivial, trivial⟩

theorem a51660 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51660 ⟨trivial, a51659, trivial⟩

theorem a51661 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1291.g51661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51662 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1291.g51662 ⟨a51661, a51660, a51658, trivial⟩

theorem a51663 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1291.g51663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51664 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1291.g51664 ⟨a51663, trivial, trivial, trivial⟩

theorem a51665 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1291.g51665 ⟨a51664, trivial, trivial⟩

theorem a51666 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51666 ⟨trivial, a51665, trivial⟩

theorem a51667 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1291.g51667 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51668 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1291.g51668 ⟨a51667, a51666, trivial⟩

theorem a51669 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1291.g51669 ⟨a51668, trivial⟩

theorem a51670 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1291.g51670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1291.g51671 ⟨a51670, trivial, trivial⟩

theorem a51672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51672 ⟨trivial, a51671, trivial⟩

theorem a51673 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1291.g51673 ⟨trivial, a51672, trivial, trivial⟩

theorem a51674 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1291.g51674 ⟨trivial, trivial, trivial, a51673, trivial⟩

theorem a51675 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1291.g51675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1291.g51676 ⟨a51675, trivial, trivial⟩

theorem a51677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51677 ⟨trivial, a51676, trivial⟩

theorem a51678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1291.g51678 ⟨trivial, a51677, trivial, trivial⟩

theorem a51679 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1291.g51679 ⟨trivial, a51678, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
