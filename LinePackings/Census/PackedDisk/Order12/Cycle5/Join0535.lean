module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2140
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2141
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2142
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2143
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0534

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a85600 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2140.g85600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85601 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2140.g85601 ⟨a85600, trivial, trivial, trivial⟩

theorem a85602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85602 ⟨trivial, a85601, trivial⟩

theorem a85603 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2140.g85603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85604 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2140.g85604 ⟨a85603, trivial, a85602, trivial⟩

theorem a85605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2140.g85605 ⟨trivial, trivial, trivial⟩

theorem a85606 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2140.g85606 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85607 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2140.g85607 ⟨a85606, a85605, trivial⟩

theorem a85608 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85608 ⟨trivial, a85607, trivial⟩

theorem a85609 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85609 ⟨trivial, a85608, trivial⟩

theorem a85610 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2140.g85610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2140.g85611 ⟨a85610, trivial, trivial, trivial⟩

theorem a85612 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85612 ⟨trivial, a85611, trivial⟩

theorem a85613 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2140.g85613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85614 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2140.g85614 ⟨a85613, a85612, trivial⟩

theorem a85615 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85615 ⟨trivial, a85614, trivial⟩

theorem a85616 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2140.g85616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85617 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2140.g85617 ⟨trivial, trivial, trivial, trivial⟩

theorem a85618 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85618 ⟨trivial, a85617, trivial⟩

theorem a85619 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85619 ⟨trivial, a85618, trivial⟩

theorem a85620 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 446 Block2140.g85620 ⟨trivial, trivial, a85619, trivial, trivial, trivial, trivial, trivial, a85616, trivial⟩

theorem a85621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2140.g85621 ⟨a85620, a85615, a85609, trivial, trivial, a85604, trivial⟩

theorem a85622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2140.g85622 ⟨a85621, trivial, trivial⟩

theorem a85623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85623 ⟨trivial, a85622, trivial⟩

theorem a85624 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2140.g85624 ⟨trivial, trivial, trivial⟩

theorem a85625 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85625 ⟨trivial, a85624, trivial⟩

theorem a85626 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2140.g85626 ⟨trivial, a85625, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85627 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2140.g85627 ⟨a85626, trivial, trivial⟩

theorem a85628 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2140.g85628 ⟨trivial, trivial, trivial, trivial⟩

theorem a85629 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2140.g85629 ⟨trivial, trivial, a85628, trivial⟩

theorem a85630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2140.g85630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2140.g85631 ⟨a85630, trivial, trivial, trivial⟩

theorem a85632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85632 ⟨trivial, a85631, trivial⟩

theorem a85633 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2140.g85633 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2140.g85634 ⟨a85633, a85632, trivial⟩

theorem a85635 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85635 ⟨trivial, a85634, trivial⟩

theorem a85636 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2140.g85636 ⟨trivial, trivial, trivial, trivial⟩

theorem a85637 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2140.g85637 ⟨trivial, a85636, trivial⟩

theorem a85638 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2140.g85638 ⟨trivial, a85637, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85639 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2140.g85639 ⟨a85638, a85635, trivial, trivial⟩

theorem a85640 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2141.g85640 ⟨trivial, a85639, trivial⟩

theorem a85641 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2141.g85641 ⟨trivial, trivial, trivial⟩

theorem a85642 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2141.g85642 ⟨trivial, a85641, trivial, trivial, trivial⟩

theorem a85643 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2141.g85643 ⟨trivial, a85642, trivial⟩

theorem a85644 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2141.g85644 ⟨trivial, a85643, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85645 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2141.g85645 ⟨a85644, a85640, a85629, trivial, trivial, a85627, trivial⟩

theorem a85646 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2141.g85646 ⟨a85645, a85623, a85599, trivial⟩

theorem a85647 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2141.g85647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2141.g85648 ⟨a85647, trivial, trivial, trivial, trivial, trivial⟩

theorem a85649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2141.g85649 ⟨a85648, trivial, trivial⟩

theorem a85650 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2141.g85650 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2141.g85651 ⟨a85650, a85649, trivial⟩

theorem a85652 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2141.g85652 ⟨trivial, trivial, a85651, trivial⟩

theorem a85653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2141.g85653 ⟨trivial, trivial, trivial, trivial⟩

theorem a85654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2141.g85654 ⟨trivial, trivial, a85653, trivial⟩

theorem a85655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2141.g85655 ⟨trivial, trivial, a85654, trivial⟩

theorem a85656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2141.g85656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2141.g85657 ⟨a85656, a85655, trivial⟩

theorem a85658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2141.g85658 ⟨trivial, trivial, trivial, trivial⟩

theorem a85659 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2141.g85659 ⟨trivial, trivial, trivial, trivial, a85658, trivial⟩

theorem a85660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2141.g85660 ⟨a85659, a85657, trivial⟩

theorem a85661 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2141.g85661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85662 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2141.g85662 ⟨a85661, trivial, trivial⟩

theorem a85663 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2141.g85663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85664 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2141.g85664 ⟨a85663, a85662, trivial⟩

theorem a85665 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2141.g85665 ⟨trivial, a85664, trivial⟩

theorem a85666 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2141.g85666 ⟨trivial, a85665, trivial, trivial⟩

theorem a85667 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2141.g85667 ⟨trivial, trivial, trivial, trivial⟩

theorem a85668 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2141.g85668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85669 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2141.g85669 ⟨a85668, a85667, trivial⟩

theorem a85670 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2141.g85670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85671 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2141.g85671 ⟨a85670, a85669, trivial⟩

theorem a85672 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2141.g85672 ⟨trivial, a85671, trivial⟩

theorem a85673 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2141.g85673 ⟨trivial, trivial, trivial, trivial⟩

theorem a85674 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2141.g85674 ⟨trivial, trivial, trivial, trivial⟩

theorem a85675 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2141.g85675 ⟨trivial, trivial, a85674, trivial⟩

theorem a85676 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2141.g85676 ⟨trivial, trivial, trivial, trivial⟩

theorem a85677 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2141.g85677 ⟨trivial, trivial, a85676, trivial⟩

theorem a85678 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2141.g85678 ⟨trivial, a85677, trivial⟩

theorem a85679 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2141.g85679 ⟨trivial, a85678, trivial, trivial⟩

theorem a85680 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2142.g85680 ⟨trivial, trivial, trivial, trivial⟩

theorem a85681 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85681 ⟨trivial, a85680, trivial⟩

theorem a85682 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2142.g85682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85683 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 22 Block2142.g85683 ⟨a85682, a85681, a85679, trivial, a85675, trivial, trivial, a85673, trivial⟩

theorem a85684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2142.g85684 ⟨a85683, a85672, a85666, trivial, trivial, a85660, trivial⟩

theorem a85685 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2142.g85685 ⟨a85684, trivial, trivial⟩

theorem a85686 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2142.g85686 ⟨trivial, trivial, trivial⟩

theorem a85687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2142.g85687 ⟨trivial, trivial, a85686, trivial⟩

theorem a85688 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2142.g85688 ⟨trivial, trivial, trivial⟩

theorem a85689 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85689 ⟨trivial, a85688, trivial⟩

theorem a85690 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85690 ⟨trivial, a85689, trivial⟩

theorem a85691 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85691 ⟨trivial, a85690, trivial⟩

theorem a85692 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2142.g85692 ⟨trivial, trivial, trivial⟩

theorem a85693 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2142.g85693 ⟨a85692, trivial⟩

theorem a85694 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2142.g85694 ⟨trivial, trivial, trivial, trivial⟩

theorem a85695 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85695 ⟨trivial, a85694, trivial⟩

theorem a85696 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85696 ⟨trivial, a85695, trivial⟩

theorem a85697 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 447 Block2142.g85697 ⟨trivial, trivial, a85696, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2142.g85698 ⟨a85697, a85693, a85691, trivial, trivial, a85687, trivial⟩

theorem a85699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2142.g85699 ⟨a85698, trivial, trivial⟩

theorem a85700 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85700 ⟨trivial, a85699, trivial⟩

theorem a85701 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2142.g85701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85702 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2142.g85702 ⟨a85701, trivial, trivial⟩

theorem a85703 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2142.g85703 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2142.g85704 ⟨a85703, a85702, trivial⟩

theorem a85705 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85705 ⟨trivial, a85704, trivial⟩

theorem a85706 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2142.g85706 ⟨trivial, trivial, trivial⟩

theorem a85707 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2142.g85707 ⟨trivial, a85706, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2142.g85708 ⟨a85707, a85705, trivial, trivial⟩

theorem a85709 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2142.g85709 ⟨trivial, trivial, trivial⟩

theorem a85710 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85710 ⟨trivial, a85709, trivial⟩

theorem a85711 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2142.g85711 ⟨trivial, a85710, trivial, trivial⟩

theorem a85712 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85712 ⟨trivial, a85711, trivial⟩

theorem a85713 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2142.g85713 ⟨trivial, a85712, trivial, trivial⟩

theorem a85714 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2142.g85714 ⟨trivial, trivial, trivial⟩

theorem a85715 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2142.g85715 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2142.g85716 ⟨a85715, a85714, trivial⟩

theorem a85717 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2142.g85717 ⟨trivial, a85716, trivial⟩

theorem a85718 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2142.g85718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85719 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2142.g85719 ⟨a85718, a85717, trivial, trivial⟩

theorem a85720 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85720 ⟨trivial, a85719, trivial⟩

theorem a85721 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2143.g85721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85722 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2143.g85722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a85721, trivial⟩

theorem a85723 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2143.g85723 ⟨a85722, a85720, a85713, trivial, trivial, a85708, trivial⟩

theorem a85724 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2143.g85724 ⟨a85723, a85700, a85685, trivial⟩

theorem a85725 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2143.g85725 ⟨trivial, trivial, trivial, trivial⟩

theorem a85726 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85726 ⟨trivial, a85725, trivial⟩

theorem a85727 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2143.g85727 ⟨a85726, a85724, trivial⟩

theorem a85728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2143.g85728 ⟨trivial, trivial, trivial⟩

theorem a85729 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2143.g85729 ⟨trivial, trivial, trivial⟩

theorem a85730 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85730 ⟨trivial, a85729, trivial⟩

theorem a85731 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2143.g85731 ⟨trivial, a85730, trivial, trivial, trivial, trivial, a85728, trivial⟩

theorem a85732 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2143.g85732 ⟨a85731, trivial, trivial⟩

theorem a85733 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2143.g85733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85734 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2143.g85734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2143.g85735 ⟨a85734, trivial, trivial⟩

theorem a85736 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85736 ⟨trivial, a85735, trivial⟩

theorem a85737 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2143.g85737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85738 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2143.g85738 ⟨a85737, a85736, a85733, a85732, trivial⟩

theorem a85739 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2143.g85739 ⟨trivial, trivial, trivial⟩

theorem a85740 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85740 ⟨trivial, a85739, trivial⟩

theorem a85741 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2143.g85741 ⟨trivial, a85740, trivial, trivial⟩

theorem a85742 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2143.g85742 ⟨trivial, trivial, trivial, trivial⟩

theorem a85743 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85743 ⟨trivial, a85742, trivial⟩

theorem a85744 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2143.g85744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85745 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2143.g85745 ⟨a85744, a85743, a85741, trivial⟩

theorem a85746 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2143.g85746 ⟨trivial, trivial, a85745, trivial⟩

theorem a85747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2143.g85747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2143.g85748 ⟨trivial, trivial, a85747, trivial⟩

theorem a85749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2143.g85749 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2143.g85750 ⟨a85749, a85748, trivial⟩

theorem a85751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2143.g85751 ⟨trivial, trivial, trivial, trivial⟩

theorem a85752 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2143.g85752 ⟨trivial, trivial, trivial, trivial, a85751, trivial⟩

theorem a85753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2143.g85753 ⟨a85752, a85750, trivial⟩

theorem a85754 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85754 ⟨trivial, a85753, trivial⟩

theorem a85755 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2143.g85755 ⟨trivial, trivial, trivial⟩

theorem a85756 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2143.g85756 ⟨trivial, trivial, trivial, trivial⟩

theorem a85757 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2143.g85757 ⟨trivial, a85756, trivial⟩

theorem a85758 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2143.g85758 ⟨trivial, a85757, trivial, trivial, trivial, trivial, a85755, trivial⟩

theorem a85759 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2143.g85759 ⟨a85758, a85754, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
