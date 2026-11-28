module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1764
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1765
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1766
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1767
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0440

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a70560 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1764.g70560 ⟨a70559, trivial⟩

theorem a70561 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1764.g70561 ⟨trivial, a70560, trivial⟩

theorem a70562 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1764.g70562 ⟨trivial, trivial, trivial, trivial⟩

theorem a70563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1764.g70563 ⟨trivial, trivial, trivial, trivial⟩

theorem a70564 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1764.g70564 ⟨trivial, a70563, trivial⟩

theorem a70565 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1764.g70565 ⟨trivial, a70564, a70562, trivial⟩

theorem a70566 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1764.g70566 ⟨a70565, trivial⟩

theorem a70567 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1764.g70567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70568 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1764.g70568 ⟨trivial, a70567, trivial⟩

theorem a70569 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1764.g70569 ⟨trivial, a70568, trivial, trivial, trivial⟩

theorem a70570 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1764.g70570 ⟨a70569, trivial⟩

theorem a70571 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1764.g70571 ⟨trivial, a70570, trivial, trivial, trivial, trivial, trivial⟩

theorem a70572 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1764.g70572 ⟨a70571, a70566, a70561, trivial, trivial, a70555, trivial⟩

theorem a70573 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1764.g70573 ⟨a70572, a70553, trivial, trivial, a70546, trivial⟩

theorem a70574 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1764.g70574 ⟨a70573, trivial, trivial, a70541, trivial⟩

theorem a70575 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1764.g70575 ⟨a70574, a70522, trivial⟩

theorem a70576 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1764.g70576 ⟨trivial, trivial, trivial, trivial⟩

theorem a70577 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1764.g70577 ⟨a70576, trivial⟩

theorem a70578 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1764.g70578 ⟨trivial, a70577, trivial, trivial, trivial, trivial, trivial⟩

theorem a70579 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1764.g70579 ⟨a70578, trivial, trivial, trivial, trivial⟩

theorem a70580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1764.g70580 ⟨a70579, trivial, trivial⟩

theorem a70581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1764.g70581 ⟨a70580, trivial, trivial⟩

theorem a70582 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1764.g70582 ⟨trivial, trivial, trivial⟩

theorem a70583 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1764.g70583 ⟨trivial, trivial, trivial⟩

theorem a70584 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1764.g70584 ⟨trivial, a70583, trivial⟩

theorem a70585 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1764.g70585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1764.g70586 ⟨a70585, a70584, trivial, trivial, a70582, trivial⟩

theorem a70587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1764.g70587 ⟨a70586, a70581, trivial⟩

theorem a70588 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1764.g70588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70589 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1764.g70589 ⟨a70588, trivial, trivial⟩

theorem a70590 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1764.g70590 ⟨trivial, trivial, trivial, trivial⟩

theorem a70591 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1764.g70591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70592 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1764.g70592 ⟨a70591, trivial, trivial, trivial, a70590, trivial⟩

theorem a70593 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1764.g70593 ⟨a70592, a70589, trivial⟩

theorem a70594 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1764.g70594 ⟨trivial, a70593, trivial⟩

theorem a70595 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1764.g70595 ⟨trivial, trivial, trivial⟩

theorem a70596 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1764.g70596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70597 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1764.g70597 ⟨a70596, trivial, a70595, trivial⟩

theorem a70598 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1764.g70598 ⟨trivial, trivial, trivial⟩

theorem a70599 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1764.g70599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70600 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1765.g70600 ⟨a70599, trivial, a70598, trivial⟩

theorem a70601 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70601 ⟨trivial, a70600, trivial⟩

theorem a70602 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1765.g70602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70603 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1765.g70603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70604 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70604 ⟨trivial, a70603, trivial⟩

theorem a70605 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1765.g70605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70606 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1765.g70606 ⟨a70605, a70604, trivial, trivial, trivial, trivial, trivial, a70602, trivial⟩

theorem a70607 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1765.g70607 ⟨a70606, a70601, trivial, trivial, trivial, a70597, trivial⟩

theorem a70608 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1765.g70608 ⟨a70607, a70594, a70587, trivial⟩

theorem a70609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1765.g70609 ⟨trivial, trivial, trivial⟩

theorem a70610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1765.g70610 ⟨a70609, trivial⟩

theorem a70611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70611 ⟨trivial, a70610, trivial⟩

theorem a70612 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1765.g70612 ⟨a70611, trivial⟩

theorem a70613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1765.g70613 ⟨a70612, trivial⟩

theorem a70614 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1765.g70614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1765.g70615 ⟨a70614, trivial, trivial⟩

theorem a70616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1765.g70616 ⟨a70615, a70613, trivial⟩

theorem a70617 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1765.g70617 ⟨trivial, trivial, trivial, trivial⟩

theorem a70618 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70618 ⟨trivial, a70617, trivial⟩

theorem a70619 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1765.g70619 ⟨trivial, a70618, trivial, trivial, trivial, trivial⟩

theorem a70620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1765.g70620 ⟨a70619, trivial, trivial, trivial, trivial⟩

theorem a70621 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1765.g70621 ⟨a70620, a70616, trivial⟩

theorem a70622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1765.g70622 ⟨trivial, trivial, trivial⟩

theorem a70623 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1765.g70623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1765.g70624 ⟨a70623, trivial, a70622, trivial⟩

theorem a70625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1765.g70625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70626 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1765.g70626 ⟨a70625, trivial, trivial⟩

theorem a70627 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1765.g70627 ⟨trivial, trivial, trivial, trivial⟩

theorem a70628 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70628 ⟨trivial, a70627, trivial⟩

theorem a70629 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1765.g70629 ⟨trivial, a70628, trivial, trivial, trivial, trivial⟩

theorem a70630 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1765.g70630 ⟨a70629, a70626, trivial⟩

theorem a70631 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70631 ⟨trivial, a70630, trivial⟩

theorem a70632 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1765.g70632 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70633 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1765.g70633 ⟨trivial, trivial, trivial, trivial⟩

theorem a70634 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1765.g70634 ⟨trivial, a70633, trivial⟩

theorem a70635 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1765.g70635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70636 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1765.g70636 ⟨a70635, a70634, trivial, trivial, trivial, a70632, trivial⟩

theorem a70637 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1765.g70637 ⟨a70636, a70631, trivial, trivial, a70624, trivial⟩

theorem a70638 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1765.g70638 ⟨a70637, a70621, trivial⟩

theorem a70639 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1765.g70639 ⟨a70638, trivial⟩

theorem a70640 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1766.g70640 ⟨trivial, trivial, trivial, trivial⟩

theorem a70641 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1766.g70641 ⟨a70640, trivial, trivial⟩

theorem a70642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1766.g70642 ⟨trivial, trivial, trivial⟩

theorem a70643 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70643 ⟨trivial, a70642, trivial⟩

theorem a70644 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70644 ⟨trivial, a70643, trivial⟩

theorem a70645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70645 ⟨trivial, a70644, trivial⟩

theorem a70646 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1766.g70646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70647 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1766.g70647 ⟨a70646, a70645, a70641, trivial⟩

theorem a70648 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1766.g70648 ⟨trivial, trivial, trivial⟩

theorem a70649 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1766.g70649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70650 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1766.g70650 ⟨a70649, trivial, a70648, trivial⟩

theorem a70651 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70651 ⟨trivial, a70650, trivial⟩

theorem a70652 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1766.g70652 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70653 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1766.g70653 ⟨trivial, trivial, trivial, trivial⟩

theorem a70654 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1766.g70654 ⟨trivial, trivial, trivial, a70653, trivial⟩

theorem a70655 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70655 ⟨trivial, a70654, trivial⟩

theorem a70656 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1766.g70656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70657 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1766.g70657 ⟨a70656, a70655, trivial, trivial, trivial, trivial, a70652, trivial⟩

theorem a70658 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1766.g70658 ⟨a70657, a70651, trivial, a70647, trivial⟩

theorem a70659 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1766.g70659 ⟨trivial, trivial, trivial⟩

theorem a70660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1766.g70660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70661 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1766.g70661 ⟨a70660, a70659, trivial⟩

theorem a70662 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70662 ⟨trivial, a70661, trivial⟩

theorem a70663 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70663 ⟨trivial, a70662, trivial⟩

theorem a70664 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1766.g70664 ⟨trivial, trivial, trivial⟩

theorem a70665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1766.g70665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70666 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1766.g70666 ⟨a70665, a70664, trivial⟩

theorem a70667 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1766.g70667 ⟨trivial, trivial, trivial⟩

theorem a70668 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1766.g70668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1766.g70669 ⟨a70668, a70667, trivial⟩

theorem a70670 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70670 ⟨trivial, a70669, trivial⟩

theorem a70671 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1766.g70671 ⟨trivial, trivial, trivial, trivial⟩

theorem a70672 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70672 ⟨trivial, a70671, trivial⟩

theorem a70673 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1766.g70673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70674 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1766.g70674 ⟨a70673, a70672, trivial, trivial, trivial, trivial, trivial⟩

theorem a70675 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1766.g70675 ⟨a70674, a70670, a70666, trivial⟩

theorem a70676 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1766.g70676 ⟨a70675, trivial⟩

theorem a70677 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1766.g70677 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70678 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1766.g70678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70679 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1766.g70679 ⟨trivial, a70678, trivial⟩

theorem a70680 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1767.g70680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70681 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1767.g70681 ⟨a70680, a70679, trivial, trivial, a70677, trivial⟩

theorem a70682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1767.g70682 ⟨trivial, trivial, trivial, trivial⟩

theorem a70683 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70683 ⟨trivial, a70682, trivial⟩

theorem a70684 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1767.g70684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1767.g70685 ⟨a70684, a70683, trivial, trivial⟩

theorem a70686 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1767.g70686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70687 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1767.g70687 ⟨a70686, a70685, trivial⟩

theorem a70688 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1767.g70688 ⟨a70687, trivial⟩

theorem a70689 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70689 ⟨trivial, a70688, trivial⟩

theorem a70690 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70690 ⟨trivial, a70689, trivial⟩

theorem a70691 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1767.g70691 ⟨trivial, trivial, trivial, trivial⟩

theorem a70692 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70692 ⟨trivial, a70691, trivial⟩

theorem a70693 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70693 ⟨trivial, a70692, trivial⟩

theorem a70694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1767.g70694 ⟨trivial, trivial, trivial⟩

theorem a70695 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70695 ⟨trivial, a70694, trivial⟩

theorem a70696 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1767.g70696 ⟨trivial, a70695, trivial, trivial⟩

theorem a70697 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1767.g70697 ⟨trivial, trivial, trivial, trivial⟩

theorem a70698 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70698 ⟨trivial, a70697, trivial⟩

theorem a70699 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1767.g70699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70700 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1767.g70700 ⟨a70699, a70698, trivial, a70696, trivial⟩

theorem a70701 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1767.g70701 ⟨a70700, trivial⟩

theorem a70702 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1767.g70702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70703 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1767.g70703 ⟨trivial, trivial, trivial, trivial⟩

theorem a70704 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70704 ⟨trivial, a70703, trivial⟩

theorem a70705 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1767.g70705 ⟨trivial, a70704, trivial, trivial, trivial⟩

theorem a70706 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1767.g70706 ⟨a70705, trivial⟩

theorem a70707 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70707 ⟨trivial, a70706, trivial⟩

theorem a70708 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1767.g70708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70709 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1767.g70709 ⟨a70708, trivial⟩

theorem a70710 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1767.g70710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70711 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1767.g70711 ⟨a70710, a70709, a70707, trivial, trivial, trivial, trivial, a70702, trivial⟩

theorem a70712 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1767.g70712 ⟨a70711, a70701, a70693, a70690, trivial, trivial, trivial, a70681, trivial⟩

theorem a70713 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1767.g70713 ⟨a70712, a70676, a70663, trivial, trivial, trivial, a70658, trivial⟩

theorem a70714 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1767.g70714 ⟨a70713, a70639, trivial, trivial, a70608, trivial⟩

theorem a70715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1767.g70715 ⟨a70714, a70575, trivial⟩

theorem a70716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1767.g70716 ⟨trivial, trivial, trivial, trivial⟩

theorem a70717 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70717 ⟨trivial, a70716, trivial⟩

theorem a70718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1767.g70718 ⟨a70717, trivial⟩

theorem a70719 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1767.g70719 ⟨trivial, a70718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
