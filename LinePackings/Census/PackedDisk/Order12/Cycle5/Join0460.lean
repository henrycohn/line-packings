module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1840
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1841
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1842
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1843
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0459

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a73600 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1840.g73600 ⟨a73599, trivial⟩

theorem a73601 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1840.g73601 ⟨trivial, trivial, trivial, trivial⟩

theorem a73602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73602 ⟨trivial, a73601, trivial⟩

theorem a73603 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1840.g73603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73604 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1840.g73604 ⟨a73603, a73602, trivial⟩

theorem a73605 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73605 ⟨trivial, a73604, trivial⟩

theorem a73606 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1840.g73606 ⟨trivial, trivial, trivial, trivial⟩

theorem a73607 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73607 ⟨trivial, a73606, trivial⟩

theorem a73608 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1840.g73608 ⟨trivial, a73607, trivial, trivial, trivial, trivial, trivial⟩

theorem a73609 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1840.g73609 ⟨a73608, a73605, trivial, trivial⟩

theorem a73610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1840.g73610 ⟨a73609, a73600, trivial⟩

theorem a73611 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1840.g73611 ⟨trivial, trivial, trivial⟩

theorem a73612 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1840.g73612 ⟨a73611, trivial⟩

theorem a73613 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73613 ⟨trivial, a73612, trivial⟩

theorem a73614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1840.g73614 ⟨trivial, a73613, trivial, trivial, trivial⟩

theorem a73615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1840.g73615 ⟨a73614, trivial, trivial⟩

theorem a73616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73616 ⟨trivial, a73615, trivial⟩

theorem a73617 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1840.g73617 ⟨trivial, trivial, trivial, trivial⟩

theorem a73618 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73618 ⟨trivial, a73617, trivial⟩

theorem a73619 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73619 ⟨trivial, a73618, trivial⟩

theorem a73620 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1840.g73620 ⟨trivial, trivial, a73619, trivial, trivial, trivial, trivial, trivial⟩

theorem a73621 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1840.g73621 ⟨a73620, trivial, trivial, trivial⟩

theorem a73622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1840.g73622 ⟨a73621, a73616, trivial⟩

theorem a73623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1840.g73623 ⟨trivial, trivial, trivial, trivial⟩

theorem a73624 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1840.g73624 ⟨trivial, trivial, trivial⟩

theorem a73625 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73625 ⟨trivial, a73624, trivial⟩

theorem a73626 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1840.g73626 ⟨trivial, trivial, trivial, trivial⟩

theorem a73627 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73627 ⟨trivial, a73626, trivial⟩

theorem a73628 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73628 ⟨trivial, a73627, trivial⟩

theorem a73629 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1840.g73629 ⟨trivial, trivial, a73628, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73630 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1840.g73630 ⟨a73629, a73625, trivial, trivial, a73623, trivial⟩

theorem a73631 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1840.g73631 ⟨a73630, a73622, trivial⟩

theorem a73632 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73632 ⟨trivial, a73631, trivial⟩

theorem a73633 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1840.g73633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73634 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1840.g73634 ⟨a73633, trivial, trivial⟩

theorem a73635 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1840.g73635 ⟨trivial, trivial, trivial⟩

theorem a73636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1840.g73636 ⟨trivial, trivial, trivial⟩

theorem a73637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73637 ⟨trivial, a73636, trivial⟩

theorem a73638 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1840.g73638 ⟨trivial, a73637, trivial⟩

theorem a73639 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1840.g73639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73640 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1841.g73640 ⟨a73639, a73638, a73635, trivial⟩

theorem a73641 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73641 ⟨trivial, a73640, trivial⟩

theorem a73642 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1841.g73642 ⟨trivial, trivial, trivial⟩

theorem a73643 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1841.g73643 ⟨trivial, a73642, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73644 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1841.g73644 ⟨a73643, a73641, trivial, trivial, trivial, a73634, trivial⟩

theorem a73645 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1841.g73645 ⟨a73644, a73632, a73610, trivial⟩

theorem a73646 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1841.g73646 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73647 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1841.g73647 ⟨a73646, trivial, trivial⟩

theorem a73648 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73648 ⟨trivial, a73647, trivial⟩

theorem a73649 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1841.g73649 ⟨trivial, trivial, a73648, trivial⟩

theorem a73650 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1841.g73650 ⟨trivial, trivial, trivial, trivial⟩

theorem a73651 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1841.g73651 ⟨a73650, trivial⟩

theorem a73652 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1841.g73652 ⟨trivial, a73651, trivial, trivial⟩

theorem a73653 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block1841.g73653 ⟨trivial, trivial, a73652, trivial, trivial, trivial, trivial⟩

theorem a73654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1841.g73654 ⟨a73653, trivial, trivial⟩

theorem a73655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1841.g73655 ⟨a73654, trivial, trivial⟩

theorem a73656 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1841.g73656 ⟨trivial, trivial, trivial⟩

theorem a73657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73657 ⟨trivial, a73656, trivial⟩

theorem a73658 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1841.g73658 ⟨trivial, trivial, trivial⟩

theorem a73659 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73659 ⟨trivial, a73658, trivial⟩

theorem a73660 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1841.g73660 ⟨trivial, trivial, trivial, trivial⟩

theorem a73661 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1841.g73661 ⟨trivial, trivial, a73660, trivial⟩

theorem a73662 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1841.g73662 ⟨trivial, trivial, trivial, trivial⟩

theorem a73663 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73663 ⟨trivial, a73662, trivial⟩

theorem a73664 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1841.g73664 ⟨trivial, a73663, trivial, trivial⟩

theorem a73665 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1841.g73665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73666 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block1841.g73666 ⟨a73665, trivial, a73664, a73661, trivial, trivial, trivial, trivial⟩

theorem a73667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1841.g73667 ⟨a73666, a73659, trivial, trivial, a73657, trivial⟩

theorem a73668 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1841.g73668 ⟨a73667, a73655, trivial⟩

theorem a73669 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1841.g73669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1841.g73670 ⟨a73669, trivial, trivial, trivial⟩

theorem a73671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1841.g73671 ⟨a73670, trivial, trivial⟩

theorem a73672 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1841.g73672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73673 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1841.g73673 ⟨a73672, trivial, trivial, trivial, trivial, trivial⟩

theorem a73674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1841.g73674 ⟨a73673, a73671, trivial⟩

theorem a73675 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73675 ⟨trivial, a73674, trivial⟩

theorem a73676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1841.g73676 ⟨trivial, trivial, trivial⟩

theorem a73677 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1841.g73677 ⟨trivial, a73676, trivial⟩

theorem a73678 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1841.g73678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1841.g73679 ⟨a73678, a73677, trivial, trivial⟩

theorem a73680 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1842.g73680 ⟨trivial, trivial, trivial⟩

theorem a73681 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73681 ⟨trivial, a73680, trivial⟩

theorem a73682 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1842.g73682 ⟨trivial, a73681, trivial, trivial⟩

theorem a73683 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1842.g73683 ⟨trivial, trivial, trivial⟩

theorem a73684 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73684 ⟨trivial, a73683, trivial⟩

theorem a73685 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1842.g73685 ⟨trivial, a73684, trivial, trivial⟩

theorem a73686 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73686 ⟨trivial, a73685, trivial⟩

theorem a73687 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1842.g73687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73688 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1842.g73688 ⟨a73687, a73686, a73682, trivial, trivial, a73679, trivial⟩

theorem a73689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1842.g73689 ⟨a73688, a73675, a73668, trivial⟩

theorem a73690 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73690 ⟨trivial, a73689, trivial⟩

theorem a73691 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1842.g73691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73692 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1842.g73692 ⟨a73691, trivial, trivial⟩

theorem a73693 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1842.g73693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73694 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1842.g73694 ⟨a73693, trivial, trivial⟩

theorem a73695 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73695 ⟨trivial, a73694, trivial⟩

theorem a73696 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1842.g73696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73697 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1842.g73697 ⟨a73696, a73695, trivial, a73692, trivial⟩

theorem a73698 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1842.g73698 ⟨trivial, trivial, trivial, trivial⟩

theorem a73699 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1842.g73699 ⟨trivial, trivial, a73698, trivial⟩

theorem a73700 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1842.g73700 ⟨trivial, trivial, trivial⟩

theorem a73701 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1842.g73701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73702 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1842.g73702 ⟨a73701, a73700, trivial⟩

theorem a73703 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73703 ⟨trivial, a73702, trivial⟩

theorem a73704 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1842.g73704 ⟨trivial, trivial, trivial, trivial⟩

theorem a73705 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73705 ⟨trivial, a73704, trivial⟩

theorem a73706 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1842.g73706 ⟨trivial, a73705, trivial, trivial, trivial, trivial, trivial⟩

theorem a73707 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1842.g73707 ⟨a73706, a73703, trivial, trivial⟩

theorem a73708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1842.g73708 ⟨trivial, trivial, trivial⟩

theorem a73709 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73709 ⟨trivial, a73708, trivial⟩

theorem a73710 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1842.g73710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1842.g73711 ⟨a73710, a73709, trivial, trivial⟩

theorem a73712 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73712 ⟨trivial, a73711, trivial⟩

theorem a73713 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1842.g73713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73714 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1842.g73714 ⟨a73713, a73712, trivial, a73707, trivial⟩

theorem a73715 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73715 ⟨trivial, a73714, trivial⟩

theorem a73716 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1842.g73716 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73717 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1842.g73717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73718 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1842.g73718 ⟨trivial, trivial, trivial, trivial, a73717, trivial⟩

theorem a73719 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1842.g73719 ⟨trivial, a73718, trivial⟩

theorem a73720 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1843.g73720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73721 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1843.g73721 ⟨a73720, a73719, trivial, trivial, trivial, trivial, trivial, trivial, a73716, trivial⟩

theorem a73722 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1843.g73722 ⟨a73721, a73715, a73699, trivial, trivial, trivial, a73697, trivial⟩

theorem a73723 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1843.g73723 ⟨a73722, a73690, a73649, a73645, trivial⟩

theorem a73724 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1843.g73724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73725 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73725 ⟨trivial, a73724, trivial⟩

theorem a73726 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1843.g73726 ⟨a73725, a73723, trivial⟩

theorem a73727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1843.g73727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73728 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1843.g73728 ⟨a73727, trivial, trivial⟩

theorem a73729 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1843.g73729 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1843.g73730 ⟨a73729, trivial, trivial⟩

theorem a73731 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73731 ⟨trivial, a73730, trivial⟩

theorem a73732 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73732 ⟨trivial, a73731, trivial⟩

theorem a73733 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1843.g73733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73734 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1843.g73734 ⟨a73733, a73732, trivial⟩

theorem a73735 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73735 ⟨trivial, a73734, trivial⟩

theorem a73736 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1843.g73736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73737 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1843.g73737 ⟨a73736, a73735, trivial, a73728, trivial⟩

theorem a73738 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1843.g73738 ⟨trivial, trivial, trivial, trivial⟩

theorem a73739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1843.g73739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73740 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1843.g73740 ⟨a73739, trivial, trivial⟩

theorem a73741 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1843.g73741 ⟨trivial, trivial, trivial⟩

theorem a73742 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73742 ⟨trivial, a73741, trivial⟩

theorem a73743 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1843.g73743 ⟨trivial, a73742, trivial, trivial⟩

theorem a73744 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1843.g73744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73745 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1843.g73745 ⟨a73744, trivial, trivial⟩

theorem a73746 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73746 ⟨trivial, a73745, trivial⟩

theorem a73747 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1843.g73747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73748 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1843.g73748 ⟨a73747, a73746, a73743, a73740, trivial⟩

theorem a73749 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73749 ⟨trivial, a73748, trivial⟩

theorem a73750 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1843.g73750 ⟨trivial, trivial, trivial, trivial⟩

theorem a73751 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1843.g73751 ⟨trivial, trivial, trivial, trivial, a73750, trivial⟩

theorem a73752 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73752 ⟨trivial, a73751, trivial⟩

theorem a73753 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1843.g73753 ⟨trivial, a73752, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73754 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1843.g73754 ⟨a73753, a73749, a73738, trivial, a73737, trivial⟩

theorem a73755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1843.g73755 ⟨trivial, trivial, trivial, trivial⟩

theorem a73756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1843.g73756 ⟨trivial, a73755, trivial⟩

theorem a73757 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1843.g73757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73758 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1843.g73758 ⟨a73757, a73756, trivial, trivial⟩

theorem a73759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1843.g73759 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
