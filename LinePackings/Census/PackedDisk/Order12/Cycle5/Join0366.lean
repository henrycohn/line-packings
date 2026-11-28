module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1464
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1465
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1466
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1467
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0365

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a58560 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1464.g58560 ⟨trivial, trivial, trivial, trivial⟩

theorem a58561 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58561 ⟨trivial, a58560, trivial⟩

theorem a58562 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1464.g58562 ⟨trivial, a58561, trivial, trivial⟩

theorem a58563 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 447 Block1464.g58563 ⟨trivial, trivial, a58562, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58564 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1464.g58564 ⟨a58563, a58559, a58555, trivial, trivial, a58548, trivial⟩

theorem a58565 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1464.g58565 ⟨a58564, a58545, trivial, trivial⟩

theorem a58566 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58566 ⟨trivial, a58565, trivial⟩

theorem a58567 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1464.g58567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1464.g58568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1464.g58569 ⟨a58568, trivial, trivial⟩

theorem a58570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58570 ⟨trivial, a58569, trivial⟩

theorem a58571 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58571 ⟨trivial, a58570, trivial⟩

theorem a58572 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1464.g58572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58573 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1464.g58573 ⟨a58572, a58571, a58567, trivial, trivial⟩

theorem a58574 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1464.g58574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58575 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1464.g58575 ⟨a58574, trivial, trivial⟩

theorem a58576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1464.g58576 ⟨trivial, trivial, a58575, trivial⟩

theorem a58577 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58577 ⟨trivial, a58576, trivial⟩

theorem a58578 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1464.g58578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58579 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1464.g58579 ⟨a58578, a58577, trivial, trivial, trivial⟩

theorem a58580 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58580 ⟨trivial, a58579, trivial⟩

theorem a58581 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1464.g58581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58582 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1464.g58582 ⟨a58581, a58580, trivial, trivial, trivial, trivial, a58573, trivial⟩

theorem a58583 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1464.g58583 ⟨a58582, a58566, a58526, a58525, trivial⟩

theorem a58584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1464.g58584 ⟨trivial, trivial, trivial, trivial⟩

theorem a58585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1464.g58585 ⟨trivial, a58584, trivial⟩

theorem a58586 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1464.g58586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1464.g58587 ⟨a58586, a58585, trivial, trivial⟩

theorem a58588 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1464.g58588 ⟨a58587, trivial⟩

theorem a58589 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1464.g58589 ⟨a58588, trivial⟩

theorem a58590 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1464.g58590 ⟨a58589, trivial, trivial⟩

theorem a58591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1464.g58591 ⟨trivial, trivial, trivial⟩

theorem a58592 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1464.g58592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1464.g58593 ⟨a58592, trivial, trivial, trivial, a58591, trivial⟩

theorem a58594 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1464.g58594 ⟨a58593, trivial, trivial⟩

theorem a58595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1464.g58595 ⟨trivial, trivial, trivial, trivial⟩

theorem a58596 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1464.g58596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58597 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1464.g58597 ⟨a58596, trivial, trivial, trivial, a58595, trivial⟩

theorem a58598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1464.g58598 ⟨a58597, a58594, trivial⟩

theorem a58599 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1464.g58599 ⟨trivial, trivial, trivial, trivial⟩

theorem a58600 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1465.g58600 ⟨a58599, trivial, a58598, trivial⟩

theorem a58601 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1465.g58601 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58602 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1465.g58602 ⟨trivial, trivial, a58601, trivial⟩

theorem a58603 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1465.g58603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58604 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1465.g58604 ⟨a58603, trivial, a58602, trivial⟩

theorem a58605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1465.g58605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58606 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1465.g58606 ⟨trivial, trivial, trivial, trivial⟩

theorem a58607 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1465.g58607 ⟨trivial, a58606, trivial⟩

theorem a58608 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1465.g58608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1465.g58609 ⟨a58608, a58607, trivial, trivial, trivial, a58605, trivial⟩

theorem a58610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1465.g58610 ⟨a58609, a58604, trivial⟩

theorem a58611 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1465.g58611 ⟨trivial, trivial, trivial, trivial⟩

theorem a58612 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1465.g58612 ⟨trivial, trivial, a58611, trivial⟩

theorem a58613 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1465.g58613 ⟨trivial, trivial, a58612, trivial⟩

theorem a58614 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1465.g58614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58615 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1465.g58615 ⟨a58614, trivial, trivial⟩

theorem a58616 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1465.g58616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58617 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1465.g58617 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58618 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1465.g58618 ⟨trivial, trivial, trivial, trivial, trivial, a58617, trivial⟩

theorem a58619 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1465.g58619 ⟨a58618, a58616, trivial⟩

theorem a58620 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1465.g58620 ⟨trivial, a58619, trivial⟩

theorem a58621 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1465.g58621 ⟨trivial, a58620, a58615, trivial⟩

theorem a58622 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1465.g58622 ⟨trivial, trivial, trivial, trivial⟩

theorem a58623 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1465.g58623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58624 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1465.g58624 ⟨a58623, trivial, a58622, trivial⟩

theorem a58625 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1465.g58625 ⟨trivial, trivial, trivial, trivial⟩

theorem a58626 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1465.g58626 ⟨trivial, trivial, trivial, trivial⟩

theorem a58627 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1465.g58627 ⟨trivial, a58626, trivial⟩

theorem a58628 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1465.g58628 ⟨trivial, a58627, trivial, trivial⟩

theorem a58629 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1465.g58629 ⟨trivial, trivial, trivial⟩

theorem a58630 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1465.g58630 ⟨trivial, a58629, trivial⟩

theorem a58631 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1465.g58631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58632 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1465.g58632 ⟨a58631, a58630, a58628, a58625, trivial, trivial, trivial, a58624, trivial⟩

theorem a58633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1465.g58633 ⟨a58632, a58621, a58613, trivial, trivial, a58610, trivial⟩

theorem a58634 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1465.g58634 ⟨a58633, trivial, trivial⟩

theorem a58635 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1465.g58635 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1465.g58636 ⟨a58635, trivial, trivial, trivial⟩

theorem a58637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1465.g58637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58638 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1465.g58638 ⟨trivial, trivial, trivial, trivial, trivial, a58637, trivial⟩

theorem a58639 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1465.g58639 ⟨a58638, a58636, trivial⟩

theorem a58640 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58640 ⟨trivial, a58639, trivial⟩

theorem a58641 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1466.g58641 ⟨trivial, trivial, trivial, trivial⟩

theorem a58642 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1466.g58642 ⟨trivial, trivial, a58641, trivial⟩

theorem a58643 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1466.g58643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58644 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1466.g58644 ⟨trivial, trivial, trivial, trivial⟩

theorem a58645 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1466.g58645 ⟨trivial, trivial, a58644, trivial⟩

theorem a58646 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58646 ⟨trivial, a58645, trivial⟩

theorem a58647 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1466.g58647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58648 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1466.g58648 ⟨a58647, a58646, trivial, a58643, trivial, trivial, trivial, a58642, trivial⟩

theorem a58649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1466.g58649 ⟨a58648, a58640, trivial, trivial⟩

theorem a58650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1466.g58650 ⟨trivial, trivial, trivial⟩

theorem a58651 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58651 ⟨trivial, a58650, trivial⟩

theorem a58652 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1466.g58652 ⟨trivial, a58651, trivial, trivial⟩

theorem a58653 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1466.g58653 ⟨trivial, trivial, trivial, trivial⟩

theorem a58654 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1466.g58654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1466.g58655 ⟨a58654, a58653, trivial⟩

theorem a58656 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58656 ⟨trivial, a58655, trivial⟩

theorem a58657 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1466.g58657 ⟨trivial, trivial, trivial⟩

theorem a58658 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1466.g58658 ⟨trivial, a58657, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58659 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1466.g58659 ⟨a58658, a58656, trivial, trivial⟩

theorem a58660 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58660 ⟨trivial, a58659, trivial⟩

theorem a58661 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1466.g58661 ⟨trivial, a58660, a58652, trivial⟩

theorem a58662 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1466.g58662 ⟨trivial, trivial, trivial⟩

theorem a58663 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58663 ⟨trivial, a58662, trivial⟩

theorem a58664 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1466.g58664 ⟨trivial, a58663, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58665 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1466.g58665 ⟨a58664, trivial, trivial⟩

theorem a58666 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58666 ⟨trivial, a58665, trivial⟩

theorem a58667 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1466.g58667 ⟨trivial, trivial, trivial, trivial⟩

theorem a58668 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58668 ⟨trivial, a58667, trivial⟩

theorem a58669 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1466.g58669 ⟨trivial, a58668, trivial, trivial, trivial⟩

theorem a58670 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1466.g58670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58671 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58671 ⟨trivial, a58670, trivial⟩

theorem a58672 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1466.g58672 ⟨trivial, a58671, trivial, trivial⟩

theorem a58673 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1466.g58673 ⟨trivial, trivial, trivial, trivial⟩

theorem a58674 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1466.g58674 ⟨trivial, a58673, trivial⟩

theorem a58675 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1466.g58675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58676 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1466.g58676 ⟨a58675, a58674, a58672, trivial, trivial, trivial, trivial, a58669, trivial⟩

theorem a58677 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1466.g58677 ⟨a58676, a58666, a58661, trivial, trivial, a58649, trivial⟩

theorem a58678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1466.g58678 ⟨a58677, a58634, trivial⟩

theorem a58679 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1466.g58679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58680 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1467.g58680 ⟨a58679, trivial, trivial⟩

theorem a58681 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1467.g58681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58682 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1467.g58682 ⟨a58681, a58680, trivial⟩

theorem a58683 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1467.g58683 ⟨trivial, a58682, trivial⟩

theorem a58684 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1467.g58684 ⟨a58683, a58678, trivial⟩

theorem a58685 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1467.g58685 ⟨trivial, trivial, trivial⟩

theorem a58686 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1467.g58686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58687 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1467.g58687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1467.g58688 ⟨a58687, a58686, trivial, trivial, trivial, a58685, trivial⟩

theorem a58689 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1467.g58689 ⟨a58688, trivial, trivial⟩

theorem a58690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58690 ⟨trivial, trivial, trivial, trivial⟩

theorem a58691 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1467.g58691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a58690, trivial⟩

theorem a58692 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1467.g58692 ⟨a58691, a58689, trivial⟩

theorem a58693 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1467.g58693 ⟨trivial, trivial, trivial⟩

theorem a58694 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1467.g58694 ⟨trivial, trivial, a58693, trivial⟩

theorem a58695 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1467.g58695 ⟨trivial, trivial, trivial⟩

theorem a58696 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1467.g58696 ⟨trivial, a58695, trivial⟩

theorem a58697 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1467.g58697 ⟨trivial, a58696, a58694, trivial⟩

theorem a58698 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58698 ⟨trivial, trivial, trivial, trivial⟩

theorem a58699 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58699 ⟨trivial, trivial, trivial, trivial⟩

theorem a58700 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1467.g58700 ⟨a58699, trivial, a58698, trivial⟩

theorem a58701 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1467.g58701 ⟨trivial, trivial, trivial⟩

theorem a58702 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1467.g58702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58703 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 62 Block1467.g58703 ⟨a58702, trivial, trivial, trivial, trivial, trivial, a58701, trivial⟩

theorem a58704 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1467.g58704 ⟨a58703, trivial, trivial⟩

theorem a58705 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1467.g58705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1467.g58706 ⟨a58705, trivial, trivial⟩

theorem a58707 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1467.g58707 ⟨trivial, a58706, trivial⟩

theorem a58708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58708 ⟨trivial, trivial, trivial, trivial⟩

theorem a58709 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58709 ⟨trivial, trivial, trivial, trivial⟩

theorem a58710 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1467.g58710 ⟨trivial, a58709, trivial⟩

theorem a58711 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1467.g58711 ⟨trivial, a58710, trivial, trivial, trivial, trivial, a58708, trivial⟩

theorem a58712 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1467.g58712 ⟨a58711, a58707, a58704, trivial⟩

theorem a58713 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1467.g58713 ⟨trivial, a58712, trivial⟩

theorem a58714 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58714 ⟨trivial, trivial, trivial, trivial⟩

theorem a58715 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58715 ⟨trivial, trivial, trivial, trivial⟩

theorem a58716 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1467.g58716 ⟨trivial, trivial, trivial, trivial⟩

theorem a58717 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1467.g58717 ⟨trivial, trivial, trivial, a58716, trivial⟩

theorem a58718 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1467.g58718 ⟨trivial, a58717, trivial⟩

theorem a58719 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 174 Block1467.g58719 ⟨trivial, a58718, trivial, a58715, trivial, trivial, trivial, a58714, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
