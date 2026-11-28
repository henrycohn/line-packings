module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1964
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1965
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1966
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1967
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0490

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a78560 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1964.g78560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78561 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1964.g78561 ⟨a78560, a78559, trivial, trivial⟩

theorem a78562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1964.g78562 ⟨a78561, trivial, trivial⟩

theorem a78563 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1964.g78563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1964.g78564 ⟨a78563, trivial, trivial, trivial, trivial⟩

theorem a78565 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1964.g78565 ⟨a78564, a78562, trivial⟩

theorem a78566 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1964.g78566 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1964.g78567 ⟨a78566, a78565, trivial⟩

theorem a78568 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78568 ⟨trivial, trivial, trivial⟩

theorem a78569 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78569 ⟨trivial, trivial, trivial⟩

theorem a78570 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1964.g78570 ⟨a78569, trivial⟩

theorem a78571 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1964.g78571 ⟨trivial, a78570, trivial⟩

theorem a78572 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1964.g78572 ⟨trivial, a78571, trivial, trivial⟩

theorem a78573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1964.g78573 ⟨a78572, a78568, trivial⟩

theorem a78574 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1964.g78574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78575 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1964.g78575 ⟨a78574, trivial⟩

theorem a78576 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1964.g78576 ⟨trivial, a78575, trivial⟩

theorem a78577 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1964.g78577 ⟨trivial, a78576, trivial⟩

theorem a78578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1964.g78578 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78579 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1964.g78579 ⟨trivial, a78578, trivial⟩

theorem a78580 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1964.g78580 ⟨trivial, a78579, trivial, trivial, trivial, trivial, trivial⟩

theorem a78581 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1964.g78581 ⟨a78580, a78577, trivial, trivial⟩

theorem a78582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1964.g78582 ⟨a78581, a78573, trivial⟩

theorem a78583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78583 ⟨trivial, trivial, trivial⟩

theorem a78584 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1964.g78584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1964.g78585 ⟨a78584, trivial, trivial, a78583, trivial⟩

theorem a78586 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1964.g78586 ⟨a78585, a78582, trivial⟩

theorem a78587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78587 ⟨trivial, trivial, trivial⟩

theorem a78588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1964.g78588 ⟨trivial, trivial, a78587, trivial⟩

theorem a78589 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78589 ⟨trivial, trivial, trivial⟩

theorem a78590 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1964.g78590 ⟨trivial, a78589, trivial⟩

theorem a78591 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1964.g78591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78592 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1964.g78592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a78591, trivial⟩

theorem a78593 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1964.g78593 ⟨a78592, a78590, trivial, trivial, a78588, trivial⟩

theorem a78594 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1964.g78594 ⟨a78593, a78586, trivial⟩

theorem a78595 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1964.g78595 ⟨trivial, a78594, trivial⟩

theorem a78596 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78596 ⟨trivial, trivial, trivial⟩

theorem a78597 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1964.g78597 ⟨trivial, a78596, trivial, trivial⟩

theorem a78598 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1964.g78598 ⟨a78597, a78595, a78567, trivial⟩

theorem a78599 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1964.g78599 ⟨trivial, trivial, trivial⟩

theorem a78600 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1965.g78600 ⟨trivial, trivial, trivial⟩

theorem a78601 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1965.g78601 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78602 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1965.g78602 ⟨a78601, a78600, trivial, trivial⟩

theorem a78603 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1965.g78603 ⟨a78602, a78599, trivial⟩

theorem a78604 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1965.g78604 ⟨trivial, trivial, trivial, trivial⟩

theorem a78605 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1965.g78605 ⟨trivial, trivial, a78604, trivial⟩

theorem a78606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1965.g78606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78607 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1965.g78607 ⟨trivial, a78606, trivial⟩

theorem a78608 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1965.g78608 ⟨trivial, a78607, trivial, trivial, trivial⟩

theorem a78609 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1965.g78609 ⟨a78608, trivial⟩

theorem a78610 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1965.g78610 ⟨trivial, a78609, trivial, trivial⟩

theorem a78611 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1965.g78611 ⟨trivial, a78610, trivial, trivial, trivial, trivial, trivial⟩

theorem a78612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1965.g78612 ⟨a78611, a78605, trivial, trivial⟩

theorem a78613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1965.g78613 ⟨a78612, a78603, trivial⟩

theorem a78614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1965.g78614 ⟨trivial, trivial, trivial⟩

theorem a78615 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1965.g78615 ⟨trivial, trivial, trivial, trivial⟩

theorem a78616 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1965.g78616 ⟨trivial, trivial, a78615, trivial⟩

theorem a78617 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1965.g78617 ⟨trivial, trivial, trivial, trivial⟩

theorem a78618 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1965.g78618 ⟨trivial, a78617, trivial⟩

theorem a78619 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1965.g78619 ⟨trivial, a78618, trivial, trivial⟩

theorem a78620 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1965.g78620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78621 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block1965.g78621 ⟨a78620, trivial, a78619, a78616, trivial, trivial, trivial, trivial⟩

theorem a78622 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1965.g78622 ⟨a78621, trivial, trivial, a78614, trivial⟩

theorem a78623 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1965.g78623 ⟨a78622, a78613, trivial⟩

theorem a78624 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1965.g78624 ⟨trivial, trivial, trivial, trivial⟩

theorem a78625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1965.g78625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78626 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1965.g78626 ⟨a78625, a78624, trivial⟩

theorem a78627 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1965.g78627 ⟨trivial, trivial, trivial⟩

theorem a78628 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1965.g78628 ⟨trivial, a78627, trivial⟩

theorem a78629 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1965.g78629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1965.g78630 ⟨a78629, a78628, a78626, trivial⟩

theorem a78631 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1965.g78631 ⟨trivial, trivial, trivial⟩

theorem a78632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1965.g78632 ⟨trivial, trivial, trivial⟩

theorem a78633 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1965.g78633 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78634 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1965.g78634 ⟨a78633, a78632, trivial⟩

theorem a78635 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1965.g78635 ⟨trivial, a78634, trivial⟩

theorem a78636 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1965.g78636 ⟨trivial, a78635, a78631, trivial⟩

theorem a78637 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1965.g78637 ⟨trivial, trivial, trivial⟩

theorem a78638 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1965.g78638 ⟨a78637, trivial⟩

theorem a78639 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1965.g78639 ⟨trivial, trivial, trivial, trivial⟩

theorem a78640 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1966.g78640 ⟨trivial, trivial, trivial, a78639, trivial⟩

theorem a78641 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1966.g78641 ⟨trivial, trivial, trivial, trivial⟩

theorem a78642 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1966.g78642 ⟨trivial, a78641, trivial⟩

theorem a78643 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1966.g78643 ⟨trivial, a78642, trivial, trivial⟩

theorem a78644 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1966.g78644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78645 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 94 Block1966.g78645 ⟨a78644, trivial, a78643, trivial, trivial, trivial, trivial, a78640, trivial⟩

theorem a78646 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1966.g78646 ⟨a78645, a78638, a78636, trivial, trivial, a78630, trivial⟩

theorem a78647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1966.g78647 ⟨a78646, a78623, trivial⟩

theorem a78648 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1966.g78648 ⟨trivial, trivial, trivial⟩

theorem a78649 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1966.g78649 ⟨trivial, a78648, trivial⟩

theorem a78650 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1966.g78650 ⟨a78649, a78647, trivial⟩

theorem a78651 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1966.g78651 ⟨trivial, trivial, trivial, trivial⟩

theorem a78652 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1966.g78652 ⟨trivial, a78651, trivial, trivial⟩

theorem a78653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1966.g78653 ⟨a78652, trivial, trivial⟩

theorem a78654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1966.g78654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78655 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1966.g78655 ⟨a78654, a78653, trivial⟩

theorem a78656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1966.g78656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1966.g78657 ⟨a78656, trivial, trivial⟩

theorem a78658 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1966.g78658 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1966.g78659 ⟨a78658, a78657, trivial⟩

theorem a78660 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1966.g78660 ⟨trivial, a78659, trivial⟩

theorem a78661 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1966.g78661 ⟨trivial, trivial, trivial, trivial⟩

theorem a78662 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1966.g78662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a78661, trivial⟩

theorem a78663 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1966.g78663 ⟨a78662, a78660, a78655, trivial⟩

theorem a78664 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1966.g78664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78665 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1966.g78665 ⟨trivial, trivial, trivial⟩

theorem a78666 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1966.g78666 ⟨trivial, trivial, trivial⟩

theorem a78667 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1966.g78667 ⟨trivial, a78666, a78665, trivial⟩

theorem a78668 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1966.g78668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78669 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1966.g78669 ⟨a78668, trivial, trivial⟩

theorem a78670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1966.g78670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1966.g78671 ⟨a78670, a78669, trivial⟩

theorem a78672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1966.g78672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78673 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1966.g78673 ⟨a78672, trivial, trivial⟩

theorem a78674 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1966.g78674 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78675 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1966.g78675 ⟨a78674, a78673, trivial⟩

theorem a78676 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1966.g78676 ⟨trivial, a78675, trivial⟩

theorem a78677 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1966.g78677 ⟨trivial, trivial, trivial, trivial⟩

theorem a78678 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1966.g78678 ⟨trivial, a78677, trivial⟩

theorem a78679 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1966.g78679 ⟨trivial, a78678, trivial, trivial, trivial, trivial, trivial⟩

theorem a78680 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1967.g78680 ⟨a78679, a78676, a78671, trivial⟩

theorem a78681 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78681 ⟨trivial, a78680, trivial⟩

theorem a78682 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1967.g78682 ⟨trivial, a78681, a78667, trivial⟩

theorem a78683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1967.g78683 ⟨trivial, trivial, trivial⟩

theorem a78684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1967.g78684 ⟨trivial, trivial, trivial, trivial⟩

theorem a78685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1967.g78685 ⟨a78684, a78683, trivial⟩

theorem a78686 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1967.g78686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78687 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1967.g78687 ⟨a78686, a78685, trivial⟩

theorem a78688 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1967.g78688 ⟨trivial, trivial, trivial⟩

theorem a78689 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1967.g78689 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1967.g78690 ⟨a78689, a78688, trivial⟩

theorem a78691 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78691 ⟨trivial, a78690, trivial⟩

theorem a78692 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1967.g78692 ⟨trivial, trivial, trivial, trivial⟩

theorem a78693 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1967.g78693 ⟨trivial, trivial, trivial, trivial⟩

theorem a78694 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78694 ⟨trivial, a78693, trivial⟩

theorem a78695 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1967.g78695 ⟨trivial, a78694, trivial, trivial, trivial, trivial, a78692, trivial⟩

theorem a78696 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1967.g78696 ⟨a78695, a78691, a78687, trivial⟩

theorem a78697 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78697 ⟨trivial, a78696, trivial⟩

theorem a78698 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1967.g78698 ⟨trivial, trivial, trivial, trivial⟩

theorem a78699 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1967.g78699 ⟨trivial, trivial, trivial, a78698, trivial⟩

theorem a78700 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1967.g78700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78701 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1967.g78701 ⟨trivial, trivial, trivial⟩

theorem a78702 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1967.g78702 ⟨trivial, a78701, trivial, trivial, trivial⟩

theorem a78703 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78703 ⟨trivial, a78702, trivial⟩

theorem a78704 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1967.g78704 ⟨trivial, a78703, trivial, trivial⟩

theorem a78705 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1967.g78705 ⟨trivial, trivial, trivial, trivial⟩

theorem a78706 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1967.g78706 ⟨trivial, trivial, trivial, trivial⟩

theorem a78707 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78707 ⟨trivial, a78706, trivial⟩

theorem a78708 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1967.g78708 ⟨trivial, a78707, trivial, a78705, trivial⟩

theorem a78709 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1967.g78709 ⟨trivial, a78708, trivial⟩

theorem a78710 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1967.g78710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78711 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block1967.g78711 ⟨a78710, a78709, a78704, trivial, a78700, trivial, trivial, trivial, a78699, trivial⟩

theorem a78712 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1967.g78712 ⟨a78711, a78697, a78682, a78664, trivial, trivial, a78663, trivial⟩

theorem a78713 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1967.g78713 ⟨a78712, a78650, a78598, a78555, trivial⟩

theorem a78714 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1967.g78714 ⟨trivial, trivial, trivial⟩

theorem a78715 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1967.g78715 ⟨trivial, a78714, trivial, trivial⟩

theorem a78716 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1967.g78716 ⟨trivial, trivial, trivial⟩

theorem a78717 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1967.g78717 ⟨a78716, trivial⟩

theorem a78718 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1967.g78718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78719 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1967.g78719 ⟨a78718, a78717, a78715, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
