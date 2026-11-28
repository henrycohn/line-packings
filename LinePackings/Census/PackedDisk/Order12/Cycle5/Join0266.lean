module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1064
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1065
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1066
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1067
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0265

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a42560 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1064.g42560 ⟨a42559, a42489, trivial⟩

theorem a42561 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1064.g42561 ⟨trivial, trivial, trivial, trivial⟩

theorem a42562 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1064.g42562 ⟨a42561, trivial⟩

theorem a42563 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1064.g42563 ⟨trivial, a42562, trivial, trivial, trivial, trivial⟩

theorem a42564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1064.g42564 ⟨a42563, trivial, trivial, trivial⟩

theorem a42565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1064.g42565 ⟨a42564, trivial, trivial⟩

theorem a42566 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42566 ⟨trivial, a42565, trivial⟩

theorem a42567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42567 ⟨trivial, a42566, trivial⟩

theorem a42568 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1064.g42568 ⟨trivial, trivial, trivial⟩

theorem a42569 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42569 ⟨trivial, a42568, trivial⟩

theorem a42570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1064.g42570 ⟨trivial, trivial, a42569, trivial⟩

theorem a42571 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1064.g42571 ⟨trivial, trivial, trivial⟩

theorem a42572 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42572 ⟨trivial, a42571, trivial⟩

theorem a42573 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42573 ⟨trivial, a42572, trivial⟩

theorem a42574 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1064.g42574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42575 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1064.g42575 ⟨a42574, a42573, trivial, trivial, a42570, trivial⟩

theorem a42576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1064.g42576 ⟨a42575, a42567, trivial⟩

theorem a42577 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1064.g42577 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42578 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1064.g42578 ⟨a42577, trivial, trivial, trivial⟩

theorem a42579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1064.g42579 ⟨a42578, trivial, trivial⟩

theorem a42580 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1064.g42580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42581 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1064.g42581 ⟨a42580, trivial, trivial, trivial⟩

theorem a42582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1064.g42582 ⟨a42581, a42579, trivial⟩

theorem a42583 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42583 ⟨trivial, a42582, trivial⟩

theorem a42584 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1064.g42584 ⟨trivial, trivial, trivial⟩

theorem a42585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1064.g42585 ⟨trivial, trivial, a42584, trivial⟩

theorem a42586 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1064.g42586 ⟨trivial, trivial, trivial⟩

theorem a42587 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42587 ⟨trivial, a42586, trivial⟩

theorem a42588 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42588 ⟨trivial, a42587, trivial⟩

theorem a42589 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1064.g42589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42590 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1064.g42590 ⟨a42589, a42588, trivial, trivial, a42585, trivial⟩

theorem a42591 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1064.g42591 ⟨a42590, a42583, trivial⟩

theorem a42592 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42592 ⟨trivial, a42591, trivial⟩

theorem a42593 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1064.g42593 ⟨trivial, trivial, trivial⟩

theorem a42594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42594 ⟨trivial, a42593, trivial⟩

theorem a42595 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42595 ⟨trivial, a42594, trivial⟩

theorem a42596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42596 ⟨trivial, a42595, trivial⟩

theorem a42597 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1064.g42597 ⟨trivial, a42596, trivial⟩

theorem a42598 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1064.g42598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42599 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1064.g42599 ⟨a42598, a42597, trivial, trivial⟩

theorem a42600 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1065.g42600 ⟨trivial, trivial, trivial, trivial⟩

theorem a42601 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42601 ⟨trivial, a42600, trivial⟩

theorem a42602 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1065.g42602 ⟨trivial, a42601, trivial, trivial⟩

theorem a42603 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1065.g42603 ⟨trivial, trivial, trivial⟩

theorem a42604 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42604 ⟨trivial, a42603, trivial⟩

theorem a42605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42605 ⟨trivial, a42604, trivial⟩

theorem a42606 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42606 ⟨trivial, a42605, trivial⟩

theorem a42607 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1065.g42607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42608 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1065.g42608 ⟨a42607, a42606, trivial, trivial⟩

theorem a42609 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42609 ⟨trivial, a42608, trivial⟩

theorem a42610 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1065.g42610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42611 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1065.g42611 ⟨a42610, trivial⟩

theorem a42612 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1065.g42612 ⟨trivial, a42611, trivial, trivial⟩

theorem a42613 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1065.g42613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42614 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42614 ⟨trivial, a42613, trivial⟩

theorem a42615 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 175 Block1065.g42615 ⟨trivial, a42614, trivial, a42612, trivial, trivial, trivial, trivial, trivial⟩

theorem a42616 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1065.g42616 ⟨a42615, a42609, trivial, a42602, trivial, trivial, a42599, trivial⟩

theorem a42617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1065.g42617 ⟨a42616, a42592, trivial, trivial, a42576, trivial⟩

theorem a42618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1065.g42618 ⟨a42617, trivial, trivial⟩

theorem a42619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1065.g42619 ⟨trivial, trivial, trivial, trivial⟩

theorem a42620 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1065.g42620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42621 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1065.g42621 ⟨a42620, trivial, trivial⟩

theorem a42622 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42622 ⟨trivial, a42621, trivial⟩

theorem a42623 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1065.g42623 ⟨trivial, trivial, trivial, trivial⟩

theorem a42624 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42624 ⟨trivial, a42623, trivial⟩

theorem a42625 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1065.g42625 ⟨trivial, a42624, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42626 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1065.g42626 ⟨a42625, a42622, trivial, trivial, a42619, trivial⟩

theorem a42627 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1065.g42627 ⟨a42626, trivial, trivial⟩

theorem a42628 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42628 ⟨trivial, a42627, trivial⟩

theorem a42629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1065.g42629 ⟨trivial, trivial, trivial, trivial⟩

theorem a42630 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1065.g42630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42631 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1065.g42631 ⟨a42630, trivial, trivial, trivial, a42629, trivial⟩

theorem a42632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1065.g42632 ⟨a42631, trivial, trivial⟩

theorem a42633 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1065.g42633 ⟨trivial, a42632, trivial⟩

theorem a42634 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1065.g42634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42635 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1065.g42635 ⟨a42634, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1065.g42636 ⟨a42635, a42633, trivial, trivial⟩

theorem a42637 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1065.g42637 ⟨trivial, trivial, trivial⟩

theorem a42638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1065.g42638 ⟨trivial, trivial, trivial, trivial⟩

theorem a42639 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1065.g42639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42640 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1066.g42640 ⟨a42639, trivial, trivial, trivial, a42638, trivial⟩

theorem a42641 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1066.g42641 ⟨a42640, a42637, trivial⟩

theorem a42642 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42642 ⟨trivial, a42641, trivial⟩

theorem a42643 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1066.g42643 ⟨trivial, trivial, trivial, trivial⟩

theorem a42644 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42644 ⟨trivial, a42643, trivial⟩

theorem a42645 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1066.g42645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42646 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1066.g42646 ⟨a42645, a42644, trivial, trivial, trivial, trivial, trivial⟩

theorem a42647 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1066.g42647 ⟨a42646, a42642, trivial, trivial⟩

theorem a42648 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42648 ⟨trivial, a42647, trivial⟩

theorem a42649 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1066.g42649 ⟨trivial, trivial, trivial⟩

theorem a42650 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1066.g42650 ⟨trivial, a42649, trivial, trivial, trivial⟩

theorem a42651 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1066.g42651 ⟨trivial, trivial, trivial, trivial⟩

theorem a42652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1066.g42652 ⟨trivial, trivial, trivial, trivial⟩

theorem a42653 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42653 ⟨trivial, a42652, trivial⟩

theorem a42654 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1066.g42654 ⟨trivial, a42653, trivial, trivial, trivial⟩

theorem a42655 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42655 ⟨trivial, a42654, trivial⟩

theorem a42656 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1066.g42656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42657 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1066.g42657 ⟨a42656, a42655, trivial, a42651, trivial, trivial, trivial, a42650, trivial⟩

theorem a42658 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1066.g42658 ⟨a42657, a42648, trivial, trivial, trivial, a42636, trivial⟩

theorem a42659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1066.g42659 ⟨a42658, a42628, a42618, trivial⟩

theorem a42660 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1066.g42660 ⟨trivial, trivial, trivial⟩

theorem a42661 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1066.g42661 ⟨trivial, trivial, trivial⟩

theorem a42662 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42662 ⟨trivial, a42661, trivial⟩

theorem a42663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1066.g42663 ⟨trivial, trivial, a42662, trivial⟩

theorem a42664 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1066.g42664 ⟨trivial, trivial, trivial⟩

theorem a42665 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42665 ⟨trivial, a42664, trivial⟩

theorem a42666 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42666 ⟨trivial, a42665, trivial⟩

theorem a42667 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1066.g42667 ⟨trivial, a42666, trivial⟩

theorem a42668 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1066.g42668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42669 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1066.g42669 ⟨a42668, a42667, trivial, trivial, trivial, a42663, trivial⟩

theorem a42670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1066.g42670 ⟨a42669, a42660, trivial⟩

theorem a42671 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1066.g42671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42672 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1066.g42672 ⟨a42671, trivial, trivial⟩

theorem a42673 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1066.g42673 ⟨trivial, trivial, trivial, trivial⟩

theorem a42674 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1066.g42674 ⟨a42673, trivial, trivial⟩

theorem a42675 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1066.g42675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42676 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1066.g42676 ⟨a42675, a42674, trivial⟩

theorem a42677 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1066.g42677 ⟨trivial, trivial, trivial, trivial⟩

theorem a42678 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1066.g42678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42679 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1066.g42679 ⟨a42678, trivial, trivial, trivial, a42677, trivial⟩

theorem a42680 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1067.g42680 ⟨a42679, a42676, trivial⟩

theorem a42681 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42681 ⟨trivial, a42680, trivial⟩

theorem a42682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1067.g42682 ⟨trivial, trivial, trivial, trivial⟩

theorem a42683 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1067.g42683 ⟨trivial, trivial, trivial, trivial⟩

theorem a42684 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42684 ⟨trivial, a42683, trivial⟩

theorem a42685 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1067.g42685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42686 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1067.g42686 ⟨a42685, a42684, trivial, trivial, trivial, a42682, trivial⟩

theorem a42687 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1067.g42687 ⟨a42686, a42681, a42672, trivial⟩

theorem a42688 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42688 ⟨trivial, a42687, trivial⟩

theorem a42689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1067.g42689 ⟨trivial, trivial, trivial⟩

theorem a42690 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42690 ⟨trivial, a42689, trivial⟩

theorem a42691 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1067.g42691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42692 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1067.g42692 ⟨a42691, a42690, trivial, trivial⟩

theorem a42693 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1067.g42693 ⟨trivial, trivial, trivial⟩

theorem a42694 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1067.g42694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42695 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1067.g42695 ⟨a42694, trivial, a42693, trivial⟩

theorem a42696 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42696 ⟨trivial, a42695, trivial⟩

theorem a42697 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1067.g42697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42698 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1067.g42698 ⟨a42697, a42696, trivial, trivial, trivial⟩

theorem a42699 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42699 ⟨trivial, a42698, trivial⟩

theorem a42700 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1067.g42700 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42701 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42701 ⟨trivial, a42700, trivial⟩

theorem a42702 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1067.g42702 ⟨trivial, a42701, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42703 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1067.g42703 ⟨a42702, a42699, trivial, trivial, trivial, a42692, trivial⟩

theorem a42704 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1067.g42704 ⟨a42703, a42688, trivial, trivial, a42670, trivial⟩

theorem a42705 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1067.g42705 ⟨a42704, trivial, trivial⟩

theorem a42706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1067.g42706 ⟨trivial, trivial, trivial, trivial⟩

theorem a42707 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1067.g42707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42708 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1067.g42708 ⟨a42707, trivial, trivial, trivial, trivial, a42706, trivial⟩

theorem a42709 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1067.g42709 ⟨a42708, trivial, trivial⟩

theorem a42710 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42710 ⟨trivial, a42709, trivial⟩

theorem a42711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1067.g42711 ⟨trivial, trivial, trivial, trivial⟩

theorem a42712 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1067.g42712 ⟨trivial, trivial, trivial, trivial⟩

theorem a42713 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1067.g42713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42714 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1067.g42714 ⟨a42713, trivial, trivial, trivial⟩

theorem a42715 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1067.g42715 ⟨trivial, a42714, trivial⟩

theorem a42716 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1067.g42716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42717 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1067.g42717 ⟨a42716, a42715, trivial, a42712, trivial, trivial, a42711, trivial⟩

theorem a42718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1067.g42718 ⟨a42717, a42710, trivial, trivial⟩

theorem a42719 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1067.g42719 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
