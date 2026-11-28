module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1664
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1665
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1666
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1667
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0409
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0412
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0414
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0415

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a66560 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1664.g66560 ⟨a66559, a66556, trivial⟩

theorem a66561 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1664.g66561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66562 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block1664.g66562 ⟨trivial, trivial, a66561, trivial, trivial⟩

theorem a66563 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1664.g66563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66564 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1664.g66564 ⟨a66563, a66562, trivial, trivial⟩

theorem a66565 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1664.g66565 ⟨trivial, trivial, trivial, trivial⟩

theorem a66566 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1664.g66566 ⟨trivial, a66565, trivial⟩

theorem a66567 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1664.g66567 ⟨trivial, a66566, trivial, trivial, trivial⟩

theorem a66568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1664.g66568 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66569 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1664.g66569 ⟨trivial, trivial, a66568, trivial⟩

theorem a66570 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1664.g66570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66571 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1664.g66571 ⟨a66570, a66569, trivial, trivial⟩

theorem a66572 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1664.g66572 ⟨trivial, a66571, trivial⟩

theorem a66573 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1664.g66573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66574 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1664.g66574 ⟨a66573, a66572, a66567, a66564, trivial⟩

theorem a66575 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1664.g66575 ⟨trivial, trivial, trivial, trivial⟩

theorem a66576 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1664.g66576 ⟨trivial, trivial, a66575, trivial⟩

theorem a66577 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1664.g66577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66578 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1664.g66578 ⟨trivial, trivial, trivial, trivial⟩

theorem a66579 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1664.g66579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66580 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1664.g66580 ⟨a66579, a66578, trivial, trivial, trivial⟩

theorem a66581 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1664.g66581 ⟨trivial, a66580, trivial⟩

theorem a66582 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1664.g66582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66583 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1664.g66583 ⟨a66582, a66581, a66577, trivial, trivial⟩

theorem a66584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1664.g66584 ⟨trivial, trivial, trivial, trivial⟩

theorem a66585 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1664.g66585 ⟨trivial, trivial, a66584, trivial⟩

theorem a66586 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1664.g66586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1664.g66587 ⟨a66586, trivial, trivial, trivial, trivial⟩

theorem a66588 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1664.g66588 ⟨trivial, a66587, trivial⟩

theorem a66589 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1664.g66589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66590 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1664.g66590 ⟨a66589, a66588, a66585, trivial, trivial⟩

theorem a66591 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1664.g66591 ⟨trivial, a66590, trivial⟩

theorem a66592 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1664.g66592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66593 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1664.g66593 ⟨a66592, a66591, trivial, a66583, trivial⟩

theorem a66594 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1664.g66594 ⟨trivial, a66593, trivial⟩

theorem a66595 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1664.g66595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66596 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1664.g66596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66597 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1664.g66597 ⟨a66596, trivial⟩

theorem a66598 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block1664.g66598 ⟨a66597, trivial, trivial, trivial, trivial, trivial, trivial, a66595, trivial⟩

theorem a66599 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1664.g66599 ⟨a66598, a66594, a66576, trivial, trivial, trivial, a66574, trivial⟩

theorem a66600 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1665.g66600 ⟨a66599, a66560, a66480, a66476, trivial⟩

theorem a66601 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1665.g66601 ⟨a66600, trivial⟩

theorem a66602 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1665.g66602 ⟨trivial, trivial, trivial, trivial⟩

theorem a66603 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1665.g66603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66604 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66604 ⟨trivial, a66603, trivial⟩

theorem a66605 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66605 ⟨trivial, a66604, trivial⟩

theorem a66606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1665.g66606 ⟨trivial, a66605, trivial, trivial⟩

theorem a66607 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66607 ⟨trivial, a66606, trivial⟩

theorem a66608 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1665.g66608 ⟨trivial, a66607, a66602, trivial⟩

theorem a66609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1665.g66609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66610 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1665.g66610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66611 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66611 ⟨trivial, a66610, trivial⟩

theorem a66612 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66612 ⟨trivial, a66611, trivial⟩

theorem a66613 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1665.g66613 ⟨trivial, a66612, trivial, trivial, trivial⟩

theorem a66614 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66614 ⟨trivial, a66613, trivial⟩

theorem a66615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1665.g66615 ⟨trivial, a66614, a66609, trivial⟩

theorem a66616 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1665.g66616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66617 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1665.g66617 ⟨a66616, a66615, trivial, trivial⟩

theorem a66618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1665.g66618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66619 ⟨trivial, a66618, trivial⟩

theorem a66620 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66620 ⟨trivial, a66619, trivial⟩

theorem a66621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1665.g66621 ⟨trivial, a66620, trivial, trivial⟩

theorem a66622 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66622 ⟨trivial, a66621, trivial⟩

theorem a66623 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1665.g66623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66624 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1665.g66624 ⟨a66623, a66622, a66617, trivial⟩

theorem a66625 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1665.g66625 ⟨trivial, a66624, trivial⟩

theorem a66626 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1665.g66626 ⟨trivial, trivial, trivial, trivial⟩

theorem a66627 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1665.g66627 ⟨a66626, trivial⟩

theorem a66628 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1665.g66628 ⟨a66627, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66629 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1665.g66629 ⟨a66628, a66625, trivial, a66608, trivial⟩

theorem a66630 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1665.g66630 ⟨a66629, trivial⟩

theorem a66631 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1665.g66631 ⟨a66630, a66601, a66426, trivial, trivial, a66390, trivial⟩

theorem a66632 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1665.g66632 ⟨a66631, a66354, a66061, trivial, a66036, trivial⟩

theorem a66633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1665.g66633 ⟨a66632, a65943, trivial, trivial⟩

theorem a66634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1665.g66634 ⟨a66633, a65514, trivial⟩

theorem a66635 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1665.g66635 ⟨trivial, trivial, trivial, trivial⟩

theorem a66636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1665.g66636 ⟨a66635, trivial, trivial⟩

theorem a66637 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1665.g66637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1665.g66638 ⟨a66637, trivial, trivial, trivial⟩

theorem a66639 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1665.g66639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66640 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66641 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1666.g66641 ⟨a66640, trivial, trivial, a66639, trivial⟩

theorem a66642 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1666.g66642 ⟨a66641, trivial, trivial, a66638, trivial⟩

theorem a66643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1666.g66643 ⟨a66642, a66636, trivial⟩

theorem a66644 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1666.g66644 ⟨trivial, trivial, trivial⟩

theorem a66645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1666.g66645 ⟨a66644, a66643, trivial⟩

theorem a66646 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66646 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1666.g66647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66648 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1666.g66648 ⟨trivial, trivial, trivial, trivial, a66647, trivial⟩

theorem a66649 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1666.g66649 ⟨a66648, trivial, a66646, trivial⟩

theorem a66650 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1666.g66650 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66651 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1666.g66651 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66652 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1666.g66652 ⟨trivial, a66651, trivial⟩

theorem a66653 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1666.g66653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1666.g66654 ⟨a66653, a66652, trivial, a66650, trivial⟩

theorem a66655 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66656 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1666.g66656 ⟨trivial, a66655, trivial⟩

theorem a66657 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1666.g66657 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66658 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1666.g66658 ⟨trivial, trivial, trivial, trivial, trivial, a66657, trivial⟩

theorem a66659 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1666.g66659 ⟨a66658, a66656, trivial, trivial, a66654, trivial⟩

theorem a66660 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1666.g66660 ⟨a66659, a66649, trivial⟩

theorem a66661 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66661 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66662 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1666.g66662 ⟨a66661, trivial, trivial, trivial⟩

theorem a66663 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1666.g66663 ⟨trivial, trivial, trivial⟩

theorem a66664 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66665 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1666.g66665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66666 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1666.g66666 ⟨a66665, trivial, trivial, trivial, a66664, trivial⟩

theorem a66667 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1666.g66667 ⟨a66666, a66663, a66662, trivial⟩

theorem a66668 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1666.g66668 ⟨trivial, a66667, trivial⟩

theorem a66669 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66671 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1666.g66671 ⟨trivial, a66670, trivial⟩

theorem a66672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1666.g66672 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66673 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1666.g66673 ⟨trivial, trivial, trivial, trivial, trivial, a66672, trivial⟩

theorem a66674 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1666.g66674 ⟨a66673, a66671, a66669, trivial⟩

theorem a66675 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1666.g66675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66676 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1666.g66676 ⟨a66675, trivial, trivial, trivial, trivial⟩

theorem a66677 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1666.g66677 ⟨trivial, a66676, trivial⟩

theorem a66678 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1666.g66678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66679 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1666.g66679 ⟨trivial, trivial, trivial, trivial, a66678, trivial⟩

theorem a66680 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1667.g66680 ⟨a66679, a66677, trivial, trivial, a66674, trivial⟩

theorem a66681 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1667.g66681 ⟨a66680, a66668, trivial, trivial, a66660, trivial⟩

theorem a66682 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1667.g66682 ⟨a66681, a66645, trivial, trivial⟩

theorem a66683 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1667.g66683 ⟨trivial, trivial, trivial⟩

theorem a66684 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1667.g66684 ⟨trivial, a66683, trivial, trivial⟩

theorem a66685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1667.g66685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1667.g66686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66687 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1667.g66687 ⟨trivial, trivial, trivial, trivial, a66686, trivial⟩

theorem a66688 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1667.g66688 ⟨a66687, a66685, trivial⟩

theorem a66689 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1667.g66689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1667.g66690 ⟨a66689, trivial, trivial, trivial⟩

theorem a66691 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1667.g66691 ⟨trivial, trivial, trivial, trivial⟩

theorem a66692 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1667.g66692 ⟨trivial, a66691, trivial⟩

theorem a66693 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1667.g66693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66694 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1667.g66694 ⟨trivial, trivial, trivial, trivial, trivial, a66693, trivial⟩

theorem a66695 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1667.g66695 ⟨a66694, a66692, trivial, trivial, a66690, trivial⟩

theorem a66696 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1667.g66696 ⟨a66695, a66688, trivial⟩

theorem a66697 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1667.g66697 ⟨trivial, trivial, trivial⟩

theorem a66698 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1667.g66698 ⟨a66697, a66696, trivial⟩

theorem a66699 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1667.g66699 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1667.g66700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66701 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1667.g66701 ⟨a66700, a66699, trivial⟩

theorem a66702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1667.g66702 ⟨trivial, trivial, trivial, trivial⟩

theorem a66703 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1667.g66703 ⟨trivial, trivial, trivial, trivial, trivial, a66702, trivial⟩

theorem a66704 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1667.g66704 ⟨a66703, trivial, a66701, trivial⟩

theorem a66705 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1667.g66705 ⟨trivial, trivial, trivial, trivial⟩

theorem a66706 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1667.g66706 ⟨trivial, trivial, trivial, trivial⟩

theorem a66707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1667.g66707 ⟨trivial, trivial, trivial, trivial⟩

theorem a66708 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1667.g66708 ⟨trivial, a66707, trivial⟩

theorem a66709 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1667.g66709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66710 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1667.g66710 ⟨trivial, trivial, trivial, trivial, trivial, a66709, trivial⟩

theorem a66711 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1667.g66711 ⟨a66710, a66708, a66706, trivial⟩

theorem a66712 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1667.g66712 ⟨trivial, a66711, trivial⟩

theorem a66713 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1667.g66713 ⟨trivial, trivial, trivial, trivial⟩

theorem a66714 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1667.g66714 ⟨trivial, trivial, trivial, a66713, trivial⟩

theorem a66715 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1667.g66715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66716 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1667.g66716 ⟨trivial, a66715, trivial⟩

theorem a66717 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1667.g66717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66718 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1667.g66718 ⟨a66717, a66716, trivial, trivial, trivial, trivial, a66714, trivial⟩

theorem a66719 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1667.g66719 ⟨a66718, a66712, trivial, a66705, trivial, trivial, a66704, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
