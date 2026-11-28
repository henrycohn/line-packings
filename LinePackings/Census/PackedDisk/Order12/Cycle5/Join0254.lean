module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1016
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1017
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1018
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1019
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0253

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40640 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1016.g40640 ⟨trivial, trivial, trivial, trivial⟩

theorem a40641 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1016.g40641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40642 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1016.g40642 ⟨a40641, a40640, trivial, trivial⟩

theorem a40643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1016.g40643 ⟨trivial, trivial, trivial, trivial⟩

theorem a40644 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1016.g40644 ⟨trivial, trivial, trivial, a40643, trivial⟩

theorem a40645 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1016.g40645 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40646 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1016.g40646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40645, trivial⟩

theorem a40647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block1016.g40647 ⟨a40646, trivial, a40644, a40642, trivial⟩

theorem a40648 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1016.g40648 ⟨trivial, trivial, trivial⟩

theorem a40649 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1016.g40649 ⟨trivial, trivial, trivial, trivial⟩

theorem a40650 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1016.g40650 ⟨trivial, trivial, trivial, trivial⟩

theorem a40651 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1016.g40651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40650, trivial⟩

theorem a40652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1016.g40652 ⟨a40651, trivial, trivial, trivial⟩

theorem a40653 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1016.g40653 ⟨trivial, a40652, trivial⟩

theorem a40654 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1016.g40654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40655 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1016.g40655 ⟨trivial, a40654, trivial⟩

theorem a40656 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1016.g40656 ⟨trivial, a40655, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40657 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1016.g40657 ⟨a40656, a40653, a40649, trivial, trivial⟩

theorem a40658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1016.g40658 ⟨trivial, trivial, trivial, trivial⟩

theorem a40659 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1016.g40659 ⟨trivial, trivial, a40658, trivial⟩

theorem a40660 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1016.g40660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40661 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1016.g40661 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40662 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1016.g40662 ⟨trivial, a40661, trivial⟩

theorem a40663 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1016.g40663 ⟨trivial, a40662, trivial, trivial, trivial, trivial, a40660, trivial⟩

theorem a40664 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block1016.g40664 ⟨a40663, trivial, a40659, a40657, trivial⟩

theorem a40665 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1016.g40665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40666 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1016.g40666 ⟨trivial, a40665, trivial⟩

theorem a40667 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1016.g40667 ⟨a40666, a40664, trivial⟩

theorem a40668 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1016.g40668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40669 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1016.g40669 ⟨trivial, trivial, trivial, trivial, a40668, trivial⟩

theorem a40670 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1016.g40670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40671 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1016.g40671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40672 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1016.g40672 ⟨trivial, a40671, trivial⟩

theorem a40673 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1016.g40673 ⟨trivial, a40672, trivial, trivial, a40670, trivial⟩

theorem a40674 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1016.g40674 ⟨trivial, a40673, trivial⟩

theorem a40675 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1016.g40675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40676 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1016.g40676 ⟨a40675, a40674, trivial, trivial, trivial, trivial, trivial, a40669, trivial⟩

theorem a40677 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1016.g40677 ⟨a40676, a40667, a40648, trivial, trivial, a40647, trivial⟩

theorem a40678 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1016.g40678 ⟨a40677, a40639, trivial, trivial⟩

theorem a40679 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1016.g40679 ⟨a40678, trivial⟩

theorem a40680 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1017.g40680 ⟨trivial, trivial, trivial, trivial⟩

theorem a40681 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1017.g40681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1017.g40682 ⟨a40681, trivial, trivial, trivial⟩

theorem a40683 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1017.g40683 ⟨trivial, trivial, trivial⟩

theorem a40684 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1017.g40684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40685 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1017.g40685 ⟨a40684, a40683, trivial, trivial⟩

theorem a40686 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40686 ⟨trivial, a40685, trivial⟩

theorem a40687 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1017.g40687 ⟨trivial, a40686, a40682, trivial⟩

theorem a40688 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1017.g40688 ⟨trivial, trivial, trivial, trivial⟩

theorem a40689 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1017.g40689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40690 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40690 ⟨trivial, a40689, trivial⟩

theorem a40691 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1017.g40691 ⟨trivial, a40690, trivial, trivial⟩

theorem a40692 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1017.g40692 ⟨trivial, trivial, a40691, trivial, trivial, trivial, a40688, trivial⟩

theorem a40693 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1017.g40693 ⟨a40692, a40687, trivial, trivial⟩

theorem a40694 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1017.g40694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40695 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1017.g40695 ⟨trivial, trivial, trivial, trivial, trivial, a40694, trivial⟩

theorem a40696 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1017.g40696 ⟨a40695, trivial, a40693, trivial⟩

theorem a40697 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40697 ⟨trivial, a40696, trivial⟩

theorem a40698 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1017.g40698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40699 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1017.g40699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40700 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1017.g40700 ⟨trivial, trivial, trivial, a40699, trivial⟩

theorem a40701 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40701 ⟨trivial, a40700, trivial⟩

theorem a40702 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1017.g40702 ⟨trivial, a40701, trivial, trivial, trivial, trivial, a40698, trivial⟩

theorem a40703 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1017.g40703 ⟨a40702, a40697, a40680, trivial, trivial⟩

theorem a40704 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1017.g40704 ⟨a40703, trivial⟩

theorem a40705 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1017.g40705 ⟨a40704, a40679, trivial, a40569, trivial⟩

theorem a40706 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1017.g40706 ⟨a40705, trivial, a40527, trivial⟩

theorem a40707 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1017.g40707 ⟨a40706, trivial, trivial⟩

theorem a40708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1017.g40708 ⟨a40707, a40493, trivial⟩

theorem a40709 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1017.g40709 ⟨trivial, trivial, trivial⟩

theorem a40710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40710 ⟨trivial, a40709, trivial⟩

theorem a40711 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1017.g40711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40712 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1017.g40712 ⟨a40711, trivial, trivial⟩

theorem a40713 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40713 ⟨trivial, a40712, trivial⟩

theorem a40714 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1017.g40714 ⟨trivial, a40713, trivial, trivial⟩

theorem a40715 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40715 ⟨trivial, a40714, trivial⟩

theorem a40716 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40716 ⟨trivial, a40715, trivial⟩

theorem a40717 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1017.g40717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40718 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1017.g40718 ⟨trivial, trivial, a40717, trivial⟩

theorem a40719 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1017.g40719 ⟨trivial, a40718, trivial⟩

theorem a40720 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1018.g40720 ⟨trivial, a40719, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40721 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1018.g40721 ⟨a40720, a40716, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1018.g40722 ⟨a40721, trivial, trivial, a40710, trivial⟩

theorem a40723 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1018.g40723 ⟨a40722, trivial, trivial⟩

theorem a40724 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1018.g40724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1018.g40725 ⟨a40724, trivial, trivial, trivial⟩

theorem a40726 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1018.g40726 ⟨trivial, trivial, trivial⟩

theorem a40727 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1018.g40727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1018.g40728 ⟨a40727, a40726, trivial, trivial, a40725, trivial⟩

theorem a40729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1018.g40729 ⟨a40728, a40723, trivial⟩

theorem a40730 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1018.g40730 ⟨trivial, trivial, trivial⟩

theorem a40731 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1018.g40731 ⟨trivial, a40730, trivial⟩

theorem a40732 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1018.g40732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1018.g40733 ⟨a40732, a40731, trivial, trivial, trivial, trivial⟩

theorem a40734 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1018.g40734 ⟨a40733, trivial, trivial⟩

theorem a40735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1018.g40735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1018.g40736 ⟨a40735, trivial, trivial⟩

theorem a40737 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1018.g40737 ⟨trivial, a40736, trivial⟩

theorem a40738 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1018.g40738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40739 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1018.g40739 ⟨a40738, a40737, a40734, trivial⟩

theorem a40740 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1018.g40740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40741 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1018.g40741 ⟨a40740, trivial, trivial, trivial, trivial⟩

theorem a40742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1018.g40742 ⟨a40741, trivial, trivial⟩

theorem a40743 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1018.g40743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1018.g40744 ⟨a40743, trivial, trivial⟩

theorem a40745 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1018.g40745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1018.g40746 ⟨a40745, trivial, trivial, trivial, a40744, trivial⟩

theorem a40747 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1018.g40747 ⟨a40746, a40742, trivial⟩

theorem a40748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1018.g40748 ⟨trivial, trivial, trivial, trivial⟩

theorem a40749 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1018.g40749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40750 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1018.g40750 ⟨a40749, trivial, trivial, trivial, a40748, trivial⟩

theorem a40751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1018.g40751 ⟨a40750, a40747, trivial⟩

theorem a40752 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1018.g40752 ⟨trivial, a40751, trivial⟩

theorem a40753 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1018.g40753 ⟨trivial, trivial, trivial⟩

theorem a40754 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1018.g40754 ⟨trivial, a40753, trivial⟩

theorem a40755 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1018.g40755 ⟨trivial, trivial, trivial⟩

theorem a40756 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1018.g40756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40757 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1018.g40757 ⟨a40756, trivial, a40755, trivial⟩

theorem a40758 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1018.g40758 ⟨trivial, a40757, trivial⟩

theorem a40759 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1018.g40759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40760 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1019.g40760 ⟨a40759, a40758, trivial, trivial, trivial, a40754, trivial⟩

theorem a40761 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1019.g40761 ⟨a40760, a40752, trivial, trivial⟩

theorem a40762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1019.g40762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40763 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1019.g40763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40764 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40764 ⟨trivial, a40763, trivial⟩

theorem a40765 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1019.g40765 ⟨trivial, a40764, trivial, trivial, a40762, trivial⟩

theorem a40766 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1019.g40766 ⟨a40765, a40761, trivial⟩

theorem a40767 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40767 ⟨trivial, a40766, trivial⟩

theorem a40768 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1019.g40768 ⟨trivial, trivial, trivial⟩

theorem a40769 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40769 ⟨trivial, a40768, trivial⟩

theorem a40770 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40770 ⟨trivial, a40769, trivial⟩

theorem a40771 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1019.g40771 ⟨trivial, a40770, trivial, trivial⟩

theorem a40772 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1019.g40772 ⟨trivial, trivial, trivial, trivial⟩

theorem a40773 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40773 ⟨trivial, a40772, trivial⟩

theorem a40774 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1019.g40774 ⟨trivial, a40773, trivial, a40771, trivial⟩

theorem a40775 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1019.g40775 ⟨trivial, trivial, trivial, trivial⟩

theorem a40776 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1019.g40776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40777 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1019.g40777 ⟨a40776, a40775, trivial⟩

theorem a40778 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1019.g40778 ⟨trivial, trivial, trivial, trivial⟩

theorem a40779 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1019.g40779 ⟨trivial, trivial, trivial, trivial, trivial, a40778, trivial⟩

theorem a40780 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1019.g40780 ⟨a40779, a40777, trivial⟩

theorem a40781 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40781 ⟨trivial, a40780, trivial⟩

theorem a40782 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1019.g40782 ⟨trivial, trivial, trivial, trivial⟩

theorem a40783 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40783 ⟨trivial, a40782, trivial⟩

theorem a40784 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1019.g40784 ⟨trivial, a40783, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40785 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1019.g40785 ⟨a40784, a40781, trivial, trivial, trivial⟩

theorem a40786 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1019.g40786 ⟨trivial, trivial, trivial⟩

theorem a40787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40787 ⟨trivial, a40786, trivial⟩

theorem a40788 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40788 ⟨trivial, a40787, trivial⟩

theorem a40789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1019.g40789 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40790 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1019.g40790 ⟨a40789, trivial, trivial⟩

theorem a40791 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1019.g40791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40792 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1019.g40792 ⟨a40791, a40790, trivial⟩

theorem a40793 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40793 ⟨trivial, a40792, trivial⟩

theorem a40794 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1019.g40794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1019.g40795 ⟨a40794, a40793, a40788, trivial, trivial⟩

theorem a40796 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40796 ⟨trivial, a40795, trivial⟩

theorem a40797 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1019.g40797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40798 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1019.g40798 ⟨a40797, a40796, a40785, trivial⟩

theorem a40799 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1019.g40799 ⟨trivial, a40798, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
