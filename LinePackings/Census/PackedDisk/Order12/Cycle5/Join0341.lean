module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1364
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1365
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1366
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1367
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0339
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0340

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a54560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54560 ⟨trivial, trivial, trivial⟩

theorem a54561 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54561 ⟨trivial, a54560, trivial⟩

theorem a54562 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54562 ⟨trivial, a54561, trivial⟩

theorem a54563 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54563 ⟨trivial, a54562, trivial⟩

theorem a54564 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1364.g54564 ⟨trivial, a54563, trivial, trivial, trivial⟩

theorem a54565 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1364.g54565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54566 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54566 ⟨trivial, a54565, trivial⟩

theorem a54567 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1364.g54567 ⟨trivial, a54566, trivial, trivial, trivial, a54564, trivial⟩

theorem a54568 : GoodAt (mkPar 12 5) tab12 [9, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54568 ⟨trivial, a54567, trivial⟩

theorem a54569 : GoodAt (mkPar 12 5) tab12 [10, 8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 2047 Block1364.g54569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54570 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 11 254 Block1364.g54570 ⟨a54569, a54568, a54559, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a54557, trivial⟩

theorem a54571 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 22 Block1364.g54571 ⟨a54570, a54553, a54513, a54503, trivial, a54502, trivial, trivial, a54501, trivial⟩

theorem a54572 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1364.g54572 ⟨a54571, a54481, a54342, a54333, a54325, trivial⟩

theorem a54573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54573 ⟨trivial, trivial, trivial⟩

theorem a54574 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1364.g54574 ⟨trivial, trivial, trivial, trivial⟩

theorem a54575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1364.g54575 ⟨a54574, trivial, trivial⟩

theorem a54576 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1364.g54576 ⟨trivial, trivial, trivial, trivial⟩

theorem a54577 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1364.g54577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54578 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1364.g54578 ⟨a54577, a54576, trivial, trivial⟩

theorem a54579 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54579 ⟨trivial, a54578, trivial⟩

theorem a54580 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1364.g54580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54581 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54581 ⟨trivial, a54580, trivial⟩

theorem a54582 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1364.g54582 ⟨trivial, a54581, trivial, trivial, trivial, trivial, trivial⟩

theorem a54583 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1364.g54583 ⟨a54582, a54579, trivial, trivial, trivial, trivial⟩

theorem a54584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1364.g54584 ⟨a54583, a54575, a54573, trivial⟩

theorem a54585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54585 ⟨trivial, trivial, trivial⟩

theorem a54586 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54586 ⟨trivial, trivial, trivial⟩

theorem a54587 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54587 ⟨trivial, trivial, trivial⟩

theorem a54588 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54588 ⟨trivial, a54587, trivial⟩

theorem a54589 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54589 ⟨trivial, a54588, trivial⟩

theorem a54590 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1364.g54590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54591 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1364.g54591 ⟨a54590, a54589, trivial, trivial, trivial, a54586, trivial⟩

theorem a54592 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1364.g54592 ⟨a54591, a54585, trivial, trivial⟩

theorem a54593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1364.g54593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1364.g54594 ⟨a54593, trivial, trivial⟩

theorem a54595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54595 ⟨trivial, trivial, trivial⟩

theorem a54596 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1364.g54596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54597 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1364.g54597 ⟨a54596, trivial, trivial, trivial⟩

theorem a54598 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1364.g54598 ⟨trivial, trivial, trivial⟩

theorem a54599 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1364.g54599 ⟨trivial, a54598, trivial⟩

theorem a54600 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1365.g54600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1365.g54601 ⟨a54600, a54599, trivial, trivial, trivial, a54597, trivial⟩

theorem a54602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1365.g54602 ⟨a54601, a54595, a54594, trivial⟩

theorem a54603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54603 ⟨trivial, a54602, trivial⟩

theorem a54604 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1365.g54604 ⟨trivial, trivial, trivial, trivial⟩

theorem a54605 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1365.g54605 ⟨a54604, a54603, trivial⟩

theorem a54606 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1365.g54606 ⟨trivial, trivial, trivial⟩

theorem a54607 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1365.g54607 ⟨trivial, trivial, trivial⟩

theorem a54608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1365.g54608 ⟨trivial, trivial, trivial⟩

theorem a54609 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54609 ⟨trivial, a54608, trivial⟩

theorem a54610 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1365.g54610 ⟨trivial, trivial, trivial, trivial⟩

theorem a54611 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1365.g54611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a54610, trivial⟩

theorem a54612 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1365.g54612 ⟨a54611, a54609, a54607, a54606, trivial⟩

theorem a54613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1365.g54613 ⟨trivial, trivial, trivial⟩

theorem a54614 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54614 ⟨trivial, a54613, trivial⟩

theorem a54615 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1365.g54615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54616 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1365.g54616 ⟨a54615, a54614, trivial, trivial, trivial⟩

theorem a54617 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54617 ⟨trivial, a54616, trivial⟩

theorem a54618 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54618 ⟨trivial, a54617, trivial⟩

theorem a54619 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1365.g54619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54620 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1365.g54620 ⟨a54619, trivial, trivial, trivial⟩

theorem a54621 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54621 ⟨trivial, a54620, trivial⟩

theorem a54622 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1365.g54622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54623 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1365.g54623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54624 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54624 ⟨trivial, a54623, trivial⟩

theorem a54625 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54625 ⟨trivial, a54624, trivial⟩

theorem a54626 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1365.g54626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54627 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54627 ⟨trivial, a54626, trivial⟩

theorem a54628 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1365.g54628 ⟨trivial, a54627, a54625, trivial, trivial, trivial, trivial, a54622, trivial⟩

theorem a54629 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1365.g54629 ⟨a54628, a54621, a54618, trivial, trivial, trivial, a54612, trivial⟩

theorem a54630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1365.g54630 ⟨a54629, a54605, a54592, trivial⟩

theorem a54631 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1365.g54631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54632 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1365.g54632 ⟨a54631, trivial, trivial, trivial⟩

theorem a54633 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1365.g54633 ⟨trivial, a54632, trivial⟩

theorem a54634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1365.g54634 ⟨a54633, a54630, trivial⟩

theorem a54635 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1365.g54635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54636 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1365.g54636 ⟨a54635, trivial, trivial, trivial⟩

theorem a54637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1365.g54637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54638 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1365.g54638 ⟨trivial, trivial, a54637, trivial⟩

theorem a54639 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1365.g54639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54640 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1366.g54640 ⟨trivial, trivial, trivial, trivial⟩

theorem a54641 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1366.g54641 ⟨trivial, trivial, trivial, trivial⟩

theorem a54642 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54642 ⟨trivial, a54641, trivial⟩

theorem a54643 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block1366.g54643 ⟨trivial, a54642, trivial, a54640, trivial, trivial, trivial, a54639, trivial⟩

theorem a54644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1366.g54644 ⟨a54643, a54638, a54636, trivial⟩

theorem a54645 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1366.g54645 ⟨trivial, trivial, trivial⟩

theorem a54646 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1366.g54646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54647 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1366.g54647 ⟨a54646, trivial, trivial, trivial⟩

theorem a54648 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1366.g54648 ⟨trivial, trivial, trivial, trivial⟩

theorem a54649 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1366.g54649 ⟨trivial, trivial, a54648, trivial⟩

theorem a54650 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1366.g54650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54651 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1366.g54651 ⟨a54650, trivial, trivial, trivial⟩

theorem a54652 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54652 ⟨trivial, a54651, trivial⟩

theorem a54653 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1366.g54653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54654 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1366.g54654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54655 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54655 ⟨trivial, a54654, trivial⟩

theorem a54656 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1366.g54656 ⟨trivial, a54655, trivial, trivial, trivial, trivial, trivial, a54653, trivial⟩

theorem a54657 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1366.g54657 ⟨a54656, a54652, a54649, a54647, trivial⟩

theorem a54658 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54658 ⟨trivial, a54657, trivial⟩

theorem a54659 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1366.g54659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54660 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1366.g54660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54661 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54661 ⟨trivial, a54660, trivial⟩

theorem a54662 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1366.g54662 ⟨trivial, a54661, trivial, trivial, trivial, trivial, a54659, trivial⟩

theorem a54663 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1366.g54663 ⟨a54662, a54658, a54645, trivial, trivial, a54644, trivial⟩

theorem a54664 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1366.g54664 ⟨a54663, a54634, a54584, trivial⟩

theorem a54665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1366.g54665 ⟨trivial, trivial, trivial⟩

theorem a54666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1366.g54666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54667 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1366.g54667 ⟨a54666, a54665, trivial, trivial⟩

theorem a54668 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1366.g54668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54669 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1366.g54669 ⟨a54668, trivial, trivial, trivial⟩

theorem a54670 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54670 ⟨trivial, a54669, trivial⟩

theorem a54671 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1366.g54671 ⟨trivial, a54670, trivial, trivial⟩

theorem a54672 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1366.g54672 ⟨trivial, trivial, trivial, trivial⟩

theorem a54673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1366.g54673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54674 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54674 ⟨trivial, a54673, trivial⟩

theorem a54675 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1366.g54675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54676 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1366.g54676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a54675, trivial⟩

theorem a54677 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1366.g54677 ⟨a54676, a54674, a54672, trivial⟩

theorem a54678 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1366.g54678 ⟨trivial, a54677, trivial⟩

theorem a54679 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1366.g54679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54680 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1367.g54680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54681 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54681 ⟨trivial, a54680, trivial⟩

theorem a54682 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1367.g54682 ⟨trivial, a54681, trivial, trivial, trivial, trivial, trivial, a54679, trivial⟩

theorem a54683 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1367.g54683 ⟨a54682, a54678, a54671, a54667, trivial⟩

theorem a54684 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1367.g54684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54685 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1367.g54685 ⟨a54684, trivial, trivial, trivial⟩

theorem a54686 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54686 ⟨trivial, a54685, trivial⟩

theorem a54687 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1367.g54687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54688 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1367.g54688 ⟨a54687, a54686, trivial, trivial, trivial⟩

theorem a54689 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1367.g54689 ⟨trivial, trivial, trivial, trivial⟩

theorem a54690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1367.g54690 ⟨trivial, trivial, trivial, trivial⟩

theorem a54691 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54691 ⟨trivial, a54690, trivial⟩

theorem a54692 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1367.g54692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54693 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1367.g54693 ⟨a54692, trivial, trivial, trivial⟩

theorem a54694 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54694 ⟨trivial, a54693, trivial⟩

theorem a54695 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1367.g54695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54696 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1367.g54696 ⟨a54695, a54694, a54691, a54689, trivial⟩

theorem a54697 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54697 ⟨trivial, a54696, trivial⟩

theorem a54698 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1367.g54698 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54699 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1367.g54699 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54700 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54700 ⟨trivial, a54699, trivial⟩

theorem a54701 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1367.g54701 ⟨trivial, a54700, trivial, trivial, trivial, trivial, a54698, trivial⟩

theorem a54702 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1367.g54702 ⟨a54701, a54697, trivial, a54688, trivial⟩

theorem a54703 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54703 ⟨trivial, a54702, trivial⟩

theorem a54704 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1367.g54704 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54705 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54705 ⟨trivial, a54704, trivial⟩

theorem a54706 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1367.g54706 ⟨trivial, a54705, trivial, trivial, trivial, trivial⟩

theorem a54707 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1367.g54707 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54708 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54708 ⟨trivial, a54707, trivial⟩

theorem a54709 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1367.g54709 ⟨trivial, a54708, trivial, trivial, trivial, trivial⟩

theorem a54710 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54710 ⟨trivial, a54709, trivial⟩

theorem a54711 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1367.g54711 ⟨trivial, a54710, trivial, trivial, trivial, trivial, a54706, trivial⟩

theorem a54712 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1367.g54712 ⟨a54711, a54703, trivial, trivial, a54683, trivial⟩

theorem a54713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1367.g54713 ⟨a54712, a54664, trivial⟩

theorem a54714 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1367.g54714 ⟨a54713, trivial⟩

theorem a54715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1367.g54715 ⟨trivial, trivial, trivial⟩

theorem a54716 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54716 ⟨trivial, a54715, trivial⟩

theorem a54717 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1367.g54717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1367.g54718 ⟨a54717, a54716, trivial, trivial⟩

theorem a54719 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1367.g54719 ⟨trivial, a54718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
