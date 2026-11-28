module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1940
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1941
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1942
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1943
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0478
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0481
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0482
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0484

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a77600 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 191 Block1940.g77600 ⟨a77599, trivial, a77597, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77601 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 174 Block1940.g77601 ⟨a77600, a77596, trivial, a77584, trivial, a77579, trivial, trivial, trivial, a77578, trivial⟩

theorem a77602 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block1940.g77602 ⟨a77601, a77574, a77522, a77519, trivial, trivial, trivial, trivial, a77513, trivial⟩

theorem a77603 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1940.g77603 ⟨a77602, a77475, a77243, a77228, trivial, trivial, a77210, trivial⟩

theorem a77604 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1940.g77604 ⟨a77603, a77056, a76549, a76506, trivial⟩

theorem a77605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1940.g77605 ⟨trivial, trivial, trivial, trivial⟩

theorem a77606 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1940.g77606 ⟨a77605, trivial⟩

theorem a77607 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1940.g77607 ⟨a77606, trivial⟩

theorem a77608 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1940.g77608 ⟨trivial, trivial, trivial, trivial⟩

theorem a77609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1940.g77609 ⟨a77608, a77607, trivial⟩

theorem a77610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1940.g77610 ⟨trivial, trivial, trivial⟩

theorem a77611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1940.g77611 ⟨a77610, trivial⟩

theorem a77612 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77612 ⟨trivial, a77611, trivial⟩

theorem a77613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77613 ⟨trivial, a77612, trivial⟩

theorem a77614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1940.g77614 ⟨trivial, trivial, trivial, trivial⟩

theorem a77615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1940.g77615 ⟨a77614, a77613, trivial⟩

theorem a77616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1940.g77616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77617 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1940.g77617 ⟨a77616, trivial⟩

theorem a77618 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77618 ⟨trivial, a77617, trivial⟩

theorem a77619 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77619 ⟨trivial, a77618, trivial⟩

theorem a77620 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1940.g77620 ⟨trivial, a77619, trivial, trivial⟩

theorem a77621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1940.g77621 ⟨a77620, a77615, trivial⟩

theorem a77622 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1940.g77622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1940.g77623 ⟨a77622, trivial, trivial, trivial, trivial⟩

theorem a77624 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1940.g77624 ⟨a77623, a77621, trivial⟩

theorem a77625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1940.g77625 ⟨trivial, trivial, trivial, trivial⟩

theorem a77626 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1940.g77626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77627 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1940.g77627 ⟨a77626, trivial, trivial, trivial, a77625, trivial⟩

theorem a77628 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1940.g77628 ⟨a77627, a77624, trivial⟩

theorem a77629 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77629 ⟨trivial, a77628, trivial⟩

theorem a77630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1940.g77630 ⟨trivial, trivial, trivial⟩

theorem a77631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77631 ⟨trivial, a77630, trivial⟩

theorem a77632 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77632 ⟨trivial, a77631, trivial⟩

theorem a77633 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1940.g77633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77634 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1940.g77634 ⟨a77633, a77632, trivial⟩

theorem a77635 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1940.g77635 ⟨trivial, trivial, trivial⟩

theorem a77636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1940.g77636 ⟨trivial, trivial, trivial⟩

theorem a77637 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1940.g77637 ⟨trivial, a77636, trivial⟩

theorem a77638 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1940.g77638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77639 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1940.g77639 ⟨a77638, a77637, a77635, trivial⟩

theorem a77640 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77640 ⟨trivial, a77639, trivial⟩

theorem a77641 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1941.g77641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77642 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77642 ⟨trivial, a77641, trivial⟩

theorem a77643 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1941.g77643 ⟨trivial, a77642, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77644 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1941.g77644 ⟨a77643, a77640, trivial, trivial, trivial, a77634, trivial⟩

theorem a77645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1941.g77645 ⟨a77644, a77629, a77609, trivial⟩

theorem a77646 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1941.g77646 ⟨trivial, trivial, trivial⟩

theorem a77647 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1941.g77647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77648 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1941.g77648 ⟨a77647, a77646, trivial⟩

theorem a77649 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1941.g77649 ⟨trivial, trivial, trivial, trivial⟩

theorem a77650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1941.g77650 ⟨a77649, trivial, trivial⟩

theorem a77651 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77651 ⟨trivial, a77650, trivial⟩

theorem a77652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77652 ⟨trivial, a77651, trivial⟩

theorem a77653 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77653 ⟨trivial, a77652, trivial⟩

theorem a77654 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1941.g77654 ⟨trivial, trivial, trivial, trivial⟩

theorem a77655 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1941.g77655 ⟨trivial, trivial, trivial, trivial⟩

theorem a77656 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77656 ⟨trivial, a77655, trivial⟩

theorem a77657 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1941.g77657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77658 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1941.g77658 ⟨a77657, a77656, trivial, trivial, trivial, a77654, trivial⟩

theorem a77659 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1941.g77659 ⟨a77658, a77653, a77648, trivial⟩

theorem a77660 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77660 ⟨trivial, a77659, trivial⟩

theorem a77661 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1941.g77661 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77662 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1941.g77662 ⟨trivial, trivial, trivial⟩

theorem a77663 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77663 ⟨trivial, a77662, trivial⟩

theorem a77664 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1941.g77664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77665 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1941.g77665 ⟨a77664, a77663, a77661, trivial, trivial⟩

theorem a77666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1941.g77666 ⟨trivial, trivial, trivial⟩

theorem a77667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77667 ⟨trivial, a77666, trivial⟩

theorem a77668 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1941.g77668 ⟨trivial, a77667, trivial, trivial⟩

theorem a77669 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1941.g77669 ⟨trivial, trivial, trivial, trivial⟩

theorem a77670 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77670 ⟨trivial, a77669, trivial⟩

theorem a77671 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1941.g77671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77672 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77672 ⟨trivial, a77671, trivial⟩

theorem a77673 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1941.g77673 ⟨trivial, a77672, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77674 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1941.g77674 ⟨a77673, a77670, trivial, a77668, trivial⟩

theorem a77675 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77675 ⟨trivial, a77674, trivial⟩

theorem a77676 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1941.g77676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77677 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1941.g77677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77678 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1941.g77678 ⟨trivial, a77677, trivial⟩

theorem a77679 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1941.g77679 ⟨trivial, a77678, trivial, trivial, trivial, trivial, trivial, trivial, a77676, trivial⟩

theorem a77680 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1942.g77680 ⟨a77679, a77675, trivial, trivial, trivial, trivial, a77665, trivial⟩

theorem a77681 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1942.g77681 ⟨a77680, a77660, trivial, a77645, trivial⟩

theorem a77682 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1942.g77682 ⟨trivial, trivial, trivial, trivial⟩

theorem a77683 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1942.g77683 ⟨trivial, trivial, trivial, a77682, trivial⟩

theorem a77684 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77684 ⟨trivial, a77683, trivial⟩

theorem a77685 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1942.g77685 ⟨a77684, a77681, trivial⟩

theorem a77686 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1942.g77686 ⟨a77685, a77604, trivial⟩

theorem a77687 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1942.g77687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77688 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77688 ⟨trivial, a77687, trivial⟩

theorem a77689 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1942.g77689 ⟨trivial, a77688, trivial, trivial, trivial⟩

theorem a77690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77690 ⟨trivial, a77689, trivial⟩

theorem a77691 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1942.g77691 ⟨a77690, trivial⟩

theorem a77692 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1942.g77692 ⟨trivial, a77691, trivial, trivial⟩

theorem a77693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1942.g77693 ⟨a77692, trivial⟩

theorem a77694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1942.g77694 ⟨a77693, trivial⟩

theorem a77695 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1942.g77695 ⟨trivial, trivial, trivial⟩

theorem a77696 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1942.g77696 ⟨trivial, a77695, trivial, trivial, trivial, trivial, trivial⟩

theorem a77697 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1942.g77697 ⟨a77696, trivial, trivial, trivial⟩

theorem a77698 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77698 ⟨trivial, a77697, trivial⟩

theorem a77699 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1942.g77699 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77700 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1942.g77700 ⟨a77699, a77698, trivial⟩

theorem a77701 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77701 ⟨trivial, a77700, trivial⟩

theorem a77702 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1942.g77702 ⟨trivial, trivial, trivial, trivial⟩

theorem a77703 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77703 ⟨trivial, a77702, trivial⟩

theorem a77704 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1942.g77704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77705 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1942.g77705 ⟨a77704, a77703, trivial, trivial, trivial, trivial, trivial⟩

theorem a77706 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1942.g77706 ⟨a77705, a77701, trivial, trivial⟩

theorem a77707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1942.g77707 ⟨a77706, a77694, trivial⟩

theorem a77708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1942.g77708 ⟨trivial, trivial, trivial⟩

theorem a77709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1942.g77709 ⟨a77708, trivial⟩

theorem a77710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1942.g77710 ⟨trivial, trivial, trivial⟩

theorem a77711 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77711 ⟨trivial, a77710, trivial⟩

theorem a77712 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77712 ⟨trivial, a77711, trivial⟩

theorem a77713 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77713 ⟨trivial, a77712, trivial⟩

theorem a77714 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1942.g77714 ⟨a77713, trivial⟩

theorem a77715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1942.g77715 ⟨a77714, a77709, trivial, trivial⟩

theorem a77716 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1942.g77716 ⟨trivial, trivial, trivial⟩

theorem a77717 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1942.g77717 ⟨a77716, trivial⟩

theorem a77718 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1942.g77718 ⟨trivial, a77717, trivial⟩

theorem a77719 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1942.g77719 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77720 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77720 ⟨trivial, a77719, trivial⟩

theorem a77721 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77721 ⟨trivial, a77720, trivial⟩

theorem a77722 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77722 ⟨trivial, a77721, trivial⟩

theorem a77723 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77723 ⟨a77722, trivial⟩

theorem a77724 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1943.g77724 ⟨trivial, a77723, trivial, trivial, trivial⟩

theorem a77725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1943.g77725 ⟨a77724, a77718, a77715, trivial⟩

theorem a77726 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1943.g77726 ⟨trivial, trivial, trivial⟩

theorem a77727 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77727 ⟨a77726, trivial⟩

theorem a77728 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1943.g77728 ⟨trivial, a77727, trivial, trivial⟩

theorem a77729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1943.g77729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1943.g77730 ⟨trivial, trivial, trivial, trivial, trivial, a77729, trivial⟩

theorem a77731 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1943.g77731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1943.g77732 ⟨a77731, trivial, trivial, a77730, trivial⟩

theorem a77733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1943.g77733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77734 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77734 ⟨trivial, a77733, trivial⟩

theorem a77735 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77735 ⟨trivial, a77734, trivial⟩

theorem a77736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1943.g77736 ⟨trivial, trivial, trivial, trivial, a77735, trivial⟩

theorem a77737 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1943.g77737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77738 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1943.g77738 ⟨trivial, trivial, trivial, trivial, a77737, trivial⟩

theorem a77739 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1943.g77739 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77740 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77740 ⟨trivial, a77739, trivial⟩

theorem a77741 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1943.g77741 ⟨trivial, a77740, trivial, trivial, trivial, trivial, a77738, trivial⟩

theorem a77742 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block1943.g77742 ⟨a77741, trivial, a77736, a77732, trivial⟩

theorem a77743 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77743 ⟨a77742, trivial⟩

theorem a77744 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1943.g77744 ⟨trivial, a77743, trivial⟩

theorem a77745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1943.g77745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77746 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1943.g77746 ⟨trivial, trivial, trivial, a77745, trivial⟩

theorem a77747 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1943.g77747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77748 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1943.g77748 ⟨trivial, trivial, a77747, a77746, trivial⟩

theorem a77749 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77749 ⟨a77748, trivial⟩

theorem a77750 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1943.g77750 ⟨trivial, trivial, trivial, trivial⟩

theorem a77751 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77751 ⟨a77750, trivial⟩

theorem a77752 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1943.g77752 ⟨a77751, a77749, trivial, trivial, trivial, trivial⟩

theorem a77753 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1943.g77753 ⟨a77752, a77744, a77728, trivial, trivial⟩

theorem a77754 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1943.g77754 ⟨a77753, a77725, trivial⟩

theorem a77755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1943.g77755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77756 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77756 ⟨a77755, trivial⟩

theorem a77757 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1943.g77757 ⟨trivial, a77756, trivial, trivial⟩

theorem a77758 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1943.g77758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77759 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1943.g77759 ⟨a77758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
