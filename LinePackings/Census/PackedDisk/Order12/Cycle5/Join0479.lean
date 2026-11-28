module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1916
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1917
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1918
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1919
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0478

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76640 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76640 ⟨trivial, a76639, trivial⟩

theorem a76641 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1916.g76641 ⟨trivial, a76640, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76642 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1916.g76642 ⟨a76641, trivial, trivial, trivial, trivial, trivial⟩

theorem a76643 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1916.g76643 ⟨a76642, a76638, trivial⟩

theorem a76644 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1916.g76644 ⟨trivial, trivial, trivial, trivial⟩

theorem a76645 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1916.g76645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76646 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1916.g76646 ⟨a76645, trivial, trivial⟩

theorem a76647 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76647 ⟨trivial, a76646, trivial⟩

theorem a76648 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1916.g76648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76649 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1916.g76649 ⟨a76648, a76647, trivial, trivial, a76644, trivial⟩

theorem a76650 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1916.g76650 ⟨a76649, a76643, trivial⟩

theorem a76651 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76651 ⟨trivial, a76650, trivial⟩

theorem a76652 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1916.g76652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76653 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1916.g76653 ⟨a76652, trivial, trivial⟩

theorem a76654 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1916.g76654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1916.g76655 ⟨a76654, trivial, trivial⟩

theorem a76656 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76656 ⟨trivial, a76655, trivial⟩

theorem a76657 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1916.g76657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76658 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1916.g76658 ⟨a76657, a76656, a76653, trivial⟩

theorem a76659 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1916.g76659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1916.g76660 ⟨a76659, trivial, trivial⟩

theorem a76661 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76661 ⟨trivial, a76660, trivial⟩

theorem a76662 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1916.g76662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76663 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1916.g76663 ⟨a76662, a76661, trivial, trivial⟩

theorem a76664 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76664 ⟨trivial, a76663, trivial⟩

theorem a76665 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76665 ⟨trivial, a76664, trivial⟩

theorem a76666 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1916.g76666 ⟨trivial, a76665, trivial, trivial⟩

theorem a76667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1916.g76667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76668 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1916.g76668 ⟨a76667, trivial, trivial⟩

theorem a76669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1916.g76669 ⟨trivial, trivial, trivial⟩

theorem a76670 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76670 ⟨trivial, a76669, trivial⟩

theorem a76671 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1916.g76671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76672 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1916.g76672 ⟨a76671, a76670, a76668, trivial⟩

theorem a76673 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1916.g76673 ⟨trivial, a76672, trivial⟩

theorem a76674 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1916.g76674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76675 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1916.g76675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76676 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1916.g76676 ⟨a76675, trivial⟩

theorem a76677 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1916.g76677 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76678 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1916.g76678 ⟨a76677, trivial⟩

theorem a76679 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1916.g76679 ⟨trivial, a76678, a76676, trivial⟩

theorem a76680 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1917.g76680 ⟨trivial, trivial, trivial, trivial⟩

theorem a76681 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76681 ⟨trivial, a76680, trivial⟩

theorem a76682 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1917.g76682 ⟨trivial, a76681, trivial, trivial, trivial⟩

theorem a76683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1917.g76683 ⟨trivial, trivial, trivial, trivial⟩

theorem a76684 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76684 ⟨trivial, a76683, trivial⟩

theorem a76685 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1917.g76685 ⟨trivial, a76684, trivial, trivial, trivial⟩

theorem a76686 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76686 ⟨trivial, a76685, trivial⟩

theorem a76687 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1917.g76687 ⟨trivial, a76686, a76682, trivial⟩

theorem a76688 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1917.g76688 ⟨a76687, trivial⟩

theorem a76689 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1917.g76689 ⟨trivial, a76688, trivial, trivial⟩

theorem a76690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1917.g76690 ⟨trivial, trivial, trivial, trivial⟩

theorem a76691 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76691 ⟨trivial, a76690, trivial⟩

theorem a76692 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1917.g76692 ⟨trivial, a76691, trivial, trivial, trivial⟩

theorem a76693 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76693 ⟨trivial, a76692, trivial⟩

theorem a76694 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1917.g76694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76695 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1917.g76695 ⟨a76694, a76693, a76689, a76679, trivial, trivial, a76674, trivial⟩

theorem a76696 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1917.g76696 ⟨a76695, a76673, a76666, trivial, trivial, a76658, trivial⟩

theorem a76697 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1917.g76697 ⟨a76696, a76651, trivial, trivial, a76637, trivial⟩

theorem a76698 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1917.g76698 ⟨a76697, a76610, trivial⟩

theorem a76699 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1917.g76699 ⟨trivial, trivial, trivial, trivial⟩

theorem a76700 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76700 ⟨trivial, a76699, trivial⟩

theorem a76701 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1917.g76701 ⟨a76700, trivial⟩

theorem a76702 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1917.g76702 ⟨a76701, trivial, trivial, trivial⟩

theorem a76703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1917.g76703 ⟨a76702, trivial, trivial⟩

theorem a76704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1917.g76704 ⟨a76703, trivial⟩

theorem a76705 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1917.g76705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76706 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1917.g76706 ⟨a76705, trivial, trivial, trivial, trivial, trivial⟩

theorem a76707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1917.g76707 ⟨a76706, trivial, trivial, trivial⟩

theorem a76708 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76708 ⟨trivial, a76707, trivial⟩

theorem a76709 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1917.g76709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76710 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1917.g76710 ⟨a76709, trivial, trivial, trivial, trivial⟩

theorem a76711 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1917.g76711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76712 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1917.g76712 ⟨a76711, trivial, trivial, trivial, trivial⟩

theorem a76713 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76713 ⟨trivial, a76712, trivial⟩

theorem a76714 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1917.g76714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76715 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1917.g76715 ⟨a76714, a76713, trivial, trivial, trivial, a76710, trivial⟩

theorem a76716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1917.g76716 ⟨a76715, a76708, trivial, trivial⟩

theorem a76717 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1917.g76717 ⟨a76716, trivial⟩

theorem a76718 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1917.g76718 ⟨trivial, a76717, trivial⟩

theorem a76719 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1917.g76719 ⟨trivial, trivial, trivial, trivial⟩

theorem a76720 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1918.g76720 ⟨a76719, a76718, trivial⟩

theorem a76721 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1918.g76721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76722 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1918.g76722 ⟨a76721, trivial, trivial⟩

theorem a76723 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1918.g76723 ⟨trivial, trivial, trivial, trivial⟩

theorem a76724 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1918.g76724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1918.g76725 ⟨a76724, trivial, a76723, trivial⟩

theorem a76726 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76726 ⟨trivial, a76725, trivial⟩

theorem a76727 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1918.g76727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76728 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1918.g76728 ⟨a76727, a76726, trivial, trivial⟩

theorem a76729 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1918.g76729 ⟨a76728, trivial⟩

theorem a76730 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76730 ⟨trivial, a76729, trivial⟩

theorem a76731 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1918.g76731 ⟨trivial, trivial, trivial⟩

theorem a76732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76732 ⟨trivial, a76731, trivial⟩

theorem a76733 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76733 ⟨trivial, a76732, trivial⟩

theorem a76734 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1918.g76734 ⟨trivial, a76733, trivial, trivial⟩

theorem a76735 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1918.g76735 ⟨trivial, trivial, trivial, trivial⟩

theorem a76736 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1918.g76736 ⟨a76735, trivial⟩

theorem a76737 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1918.g76737 ⟨trivial, a76736, trivial, trivial, trivial, a76734, trivial⟩

theorem a76738 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1918.g76738 ⟨a76737, a76730, trivial, trivial, a76722, trivial⟩

theorem a76739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1918.g76739 ⟨a76738, a76720, trivial, trivial⟩

theorem a76740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1918.g76740 ⟨a76739, a76704, trivial⟩

theorem a76741 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1918.g76741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76742 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1918.g76742 ⟨a76741, trivial, trivial⟩

theorem a76743 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1918.g76743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76744 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1918.g76744 ⟨a76743, trivial, trivial⟩

theorem a76745 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76745 ⟨trivial, a76744, trivial⟩

theorem a76746 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1918.g76746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76747 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1918.g76747 ⟨a76746, a76745, trivial, trivial, trivial, trivial, trivial⟩

theorem a76748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1918.g76748 ⟨a76747, a76742, trivial⟩

theorem a76749 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1918.g76749 ⟨trivial, trivial, trivial, trivial⟩

theorem a76750 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1918.g76750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1918.g76751 ⟨a76750, trivial, trivial, trivial, trivial⟩

theorem a76752 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76752 ⟨trivial, a76751, trivial⟩

theorem a76753 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1918.g76753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76754 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1918.g76754 ⟨a76753, a76752, trivial, trivial, trivial⟩

theorem a76755 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1918.g76755 ⟨a76754, trivial⟩

theorem a76756 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76756 ⟨trivial, a76755, trivial⟩

theorem a76757 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1918.g76757 ⟨trivial, a76756, trivial⟩

theorem a76758 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1918.g76758 ⟨trivial, trivial, trivial⟩

theorem a76759 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1918.g76759 ⟨a76758, trivial⟩

theorem a76760 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1919.g76760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76761 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1919.g76761 ⟨a76760, trivial⟩

theorem a76762 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76762 ⟨trivial, a76761, trivial⟩

theorem a76763 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1919.g76763 ⟨trivial, trivial, a76762, trivial, trivial, trivial, trivial, trivial⟩

theorem a76764 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1919.g76764 ⟨a76763, a76759, a76757, trivial, trivial, a76749, trivial⟩

theorem a76765 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1919.g76765 ⟨a76764, trivial, trivial, a76748, trivial⟩

theorem a76766 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1919.g76766 ⟨a76765, a76740, trivial⟩

theorem a76767 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1919.g76767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1919.g76768 ⟨a76767, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1919.g76769 ⟨a76768, trivial, trivial⟩

theorem a76770 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1919.g76770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1919.g76771 ⟨a76770, trivial, trivial⟩

theorem a76772 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76772 ⟨trivial, a76771, trivial⟩

theorem a76773 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1919.g76773 ⟨trivial, trivial, trivial, trivial⟩

theorem a76774 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76774 ⟨trivial, a76773, trivial⟩

theorem a76775 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1919.g76775 ⟨trivial, a76774, trivial, trivial, trivial, trivial, trivial⟩

theorem a76776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1919.g76776 ⟨a76775, a76772, a76769, trivial⟩

theorem a76777 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1919.g76777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76778 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1919.g76778 ⟨a76777, trivial, trivial⟩

theorem a76779 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1919.g76779 ⟨a76778, trivial⟩

theorem a76780 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1919.g76780 ⟨trivial, trivial, trivial, trivial⟩

theorem a76781 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1919.g76781 ⟨trivial, trivial, trivial, trivial⟩

theorem a76782 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76782 ⟨trivial, a76781, trivial⟩

theorem a76783 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1919.g76783 ⟨trivial, a76782, trivial, a76780, trivial⟩

theorem a76784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1919.g76784 ⟨trivial, trivial, trivial, trivial⟩

theorem a76785 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76785 ⟨trivial, a76784, trivial⟩

theorem a76786 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76786 ⟨trivial, a76785, trivial⟩

theorem a76787 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76787 ⟨trivial, a76786, trivial⟩

theorem a76788 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1919.g76788 ⟨trivial, trivial, trivial, trivial⟩

theorem a76789 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1919.g76789 ⟨a76788, trivial⟩

theorem a76790 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1919.g76790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76791 ⟨trivial, a76790, trivial⟩

theorem a76792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1919.g76792 ⟨trivial, a76791, trivial, trivial, trivial⟩

theorem a76793 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1919.g76793 ⟨a76792, trivial⟩

theorem a76794 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76794 ⟨trivial, a76793, trivial⟩

theorem a76795 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76795 ⟨trivial, a76794, trivial⟩

theorem a76796 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1919.g76796 ⟨trivial, trivial, trivial, trivial⟩

theorem a76797 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76797 ⟨trivial, a76796, trivial⟩

theorem a76798 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1919.g76798 ⟨trivial, a76797, trivial⟩

theorem a76799 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 207 Block1919.g76799 ⟨trivial, trivial, a76798, a76795, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
