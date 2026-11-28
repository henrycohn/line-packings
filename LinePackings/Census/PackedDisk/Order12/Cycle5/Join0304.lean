module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1216
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1217
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1218
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1219
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0300
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0301
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0302
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0303

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48640 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1216.g48640 ⟨trivial, a48639, a48637, trivial⟩

theorem a48641 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1216.g48641 ⟨trivial, trivial, a48640, trivial⟩

theorem a48642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1216.g48642 ⟨trivial, trivial, trivial⟩

theorem a48643 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1216.g48643 ⟨trivial, trivial, trivial, trivial⟩

theorem a48644 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1216.g48644 ⟨trivial, a48643, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48645 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1216.g48645 ⟨a48644, trivial, trivial⟩

theorem a48646 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1216.g48646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1216.g48647 ⟨a48646, a48645, trivial⟩

theorem a48648 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48648 ⟨trivial, a48647, trivial⟩

theorem a48649 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1216.g48649 ⟨trivial, trivial, trivial⟩

theorem a48650 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1216.g48650 ⟨trivial, a48649, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48651 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1216.g48651 ⟨a48650, a48648, trivial, a48642, trivial⟩

theorem a48652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1216.g48652 ⟨trivial, trivial, trivial, trivial⟩

theorem a48653 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1216.g48653 ⟨trivial, trivial, a48652, trivial⟩

theorem a48654 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1216.g48654 ⟨trivial, trivial, trivial, trivial⟩

theorem a48655 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1216.g48655 ⟨trivial, a48654, trivial, trivial, trivial, trivial⟩

theorem a48656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1216.g48656 ⟨a48655, trivial, trivial⟩

theorem a48657 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1216.g48657 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48658 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1216.g48658 ⟨a48657, a48656, trivial⟩

theorem a48659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1216.g48659 ⟨trivial, trivial, trivial⟩

theorem a48660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1216.g48660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1216.g48661 ⟨a48660, trivial, trivial⟩

theorem a48662 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48662 ⟨trivial, a48661, trivial⟩

theorem a48663 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48663 ⟨trivial, a48662, trivial⟩

theorem a48664 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1216.g48664 ⟨trivial, a48663, a48659, trivial⟩

theorem a48665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1216.g48665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48666 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1216.g48666 ⟨a48665, trivial, trivial⟩

theorem a48667 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1216.g48667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48668 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1216.g48668 ⟨a48667, a48666, trivial⟩

theorem a48669 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48669 ⟨trivial, a48668, trivial⟩

theorem a48670 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1216.g48670 ⟨trivial, trivial, trivial, trivial⟩

theorem a48671 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48671 ⟨trivial, a48670, trivial⟩

theorem a48672 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1216.g48672 ⟨trivial, a48671, trivial, trivial⟩

theorem a48673 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1216.g48673 ⟨trivial, trivial, a48672, trivial, trivial, trivial, trivial, trivial⟩

theorem a48674 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1216.g48674 ⟨a48673, a48669, a48664, a48658, trivial⟩

theorem a48675 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48675 ⟨trivial, a48674, trivial⟩

theorem a48676 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1216.g48676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48677 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1216.g48677 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48678 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1216.g48678 ⟨trivial, a48677, trivial⟩

theorem a48679 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1216.g48679 ⟨trivial, a48678, trivial, trivial, trivial, trivial, a48676, trivial⟩

theorem a48680 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1217.g48680 ⟨a48679, a48675, a48653, a48651, trivial⟩

theorem a48681 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48681 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48682 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1217.g48682 ⟨a48681, trivial⟩

theorem a48683 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1217.g48683 ⟨a48682, a48680, trivial⟩

theorem a48684 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48685 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48686 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1217.g48686 ⟨trivial, a48685, trivial⟩

theorem a48687 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1217.g48687 ⟨trivial, a48686, trivial, trivial, a48684, trivial⟩

theorem a48688 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48690 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1217.g48690 ⟨trivial, a48689, trivial⟩

theorem a48691 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1217.g48691 ⟨trivial, a48690, trivial, a48688, trivial⟩

theorem a48692 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1217.g48692 ⟨a48691, trivial⟩

theorem a48693 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1217.g48693 ⟨trivial, trivial, trivial, trivial⟩

theorem a48694 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1217.g48694 ⟨trivial, trivial, trivial, trivial⟩

theorem a48695 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1217.g48695 ⟨trivial, a48694, a48693, trivial⟩

theorem a48696 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1217.g48696 ⟨trivial, a48695, trivial⟩

theorem a48697 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1217.g48697 ⟨trivial, a48696, trivial, trivial, trivial, trivial⟩

theorem a48698 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1217.g48698 ⟨trivial, trivial, trivial, trivial⟩

theorem a48699 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1217.g48699 ⟨trivial, trivial, trivial, trivial⟩

theorem a48700 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1217.g48700 ⟨trivial, a48699, trivial⟩

theorem a48701 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1217.g48701 ⟨trivial, a48700, trivial, trivial⟩

theorem a48702 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1217.g48702 ⟨trivial, trivial, trivial, trivial⟩

theorem a48703 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1217.g48703 ⟨trivial, a48702, trivial, trivial⟩

theorem a48704 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1217.g48704 ⟨trivial, a48703, trivial⟩

theorem a48705 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1217.g48705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48706 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1217.g48706 ⟨a48705, a48704, a48701, trivial, a48698, trivial⟩

theorem a48707 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1217.g48707 ⟨trivial, a48706, trivial⟩

theorem a48708 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1217.g48708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48709 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1217.g48709 ⟨a48708, a48707, trivial, trivial, a48697, trivial⟩

theorem a48710 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1217.g48710 ⟨a48709, trivial⟩

theorem a48711 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1217.g48711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48712 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1217.g48712 ⟨a48711, trivial⟩

theorem a48713 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1217.g48713 ⟨a48712, a48710, a48692, trivial, trivial, trivial, a48687, trivial⟩

theorem a48714 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1217.g48714 ⟨a48713, a48683, a48641, a48634, trivial, trivial, a48621, trivial⟩

theorem a48715 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1217.g48715 ⟨a48714, a48600, a48461, trivial, trivial, a48455, trivial⟩

theorem a48716 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1217.g48716 ⟨a48715, a48399, trivial, trivial, a48221, trivial⟩

theorem a48717 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1217.g48717 ⟨a48716, a48044, trivial⟩

theorem a48718 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48719 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1217.g48719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48720 ⟨trivial, a48719, trivial⟩

theorem a48721 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48721 ⟨trivial, a48720, trivial⟩

theorem a48722 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1218.g48722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48723 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1218.g48723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a48722, trivial⟩

theorem a48724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1218.g48724 ⟨a48723, a48721, a48718, trivial⟩

theorem a48725 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48725 ⟨trivial, a48724, trivial⟩

theorem a48726 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1218.g48726 ⟨trivial, trivial, trivial, trivial⟩

theorem a48727 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1218.g48727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48728 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48728 ⟨trivial, a48727, trivial⟩

theorem a48729 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1218.g48729 ⟨trivial, a48728, trivial, trivial, trivial, a48726, trivial⟩

theorem a48730 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1218.g48730 ⟨a48729, a48725, trivial, trivial⟩

theorem a48731 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1218.g48731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48732 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1218.g48732 ⟨trivial, trivial, trivial, trivial, a48731, trivial⟩

theorem a48733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1218.g48733 ⟨a48732, a48730, trivial⟩

theorem a48734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1218.g48734 ⟨a48733, trivial⟩

theorem a48735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1218.g48735 ⟨a48734, trivial, trivial⟩

theorem a48736 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1218.g48736 ⟨a48735, trivial⟩

theorem a48737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1218.g48737 ⟨a48736, trivial⟩

theorem a48738 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1218.g48738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48739 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1218.g48739 ⟨a48738, trivial, trivial⟩

theorem a48740 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48740 ⟨trivial, a48739, trivial⟩

theorem a48741 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1218.g48741 ⟨trivial, trivial, trivial, trivial⟩

theorem a48742 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48742 ⟨trivial, a48741, trivial⟩

theorem a48743 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1218.g48743 ⟨trivial, a48742, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48744 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1218.g48744 ⟨a48743, a48740, trivial, trivial, trivial⟩

theorem a48745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1218.g48745 ⟨a48744, trivial, trivial⟩

theorem a48746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48746 ⟨trivial, a48745, trivial⟩

theorem a48747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1218.g48747 ⟨trivial, trivial, trivial, trivial⟩

theorem a48748 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1218.g48748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1218.g48749 ⟨a48748, trivial, trivial⟩

theorem a48750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48750 ⟨trivial, a48749, trivial⟩

theorem a48751 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1218.g48751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48752 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1218.g48752 ⟨a48751, a48750, trivial, trivial⟩

theorem a48753 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48753 ⟨trivial, a48752, trivial⟩

theorem a48754 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48754 ⟨trivial, a48753, trivial⟩

theorem a48755 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1218.g48755 ⟨trivial, trivial, trivial, trivial⟩

theorem a48756 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1218.g48756 ⟨trivial, a48755, trivial⟩

theorem a48757 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1218.g48757 ⟨trivial, a48756, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48758 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1218.g48758 ⟨a48757, a48754, trivial, trivial, a48747, trivial⟩

theorem a48759 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1218.g48759 ⟨a48758, a48746, trivial⟩

theorem a48760 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1219.g48760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48761 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1219.g48761 ⟨a48760, trivial, trivial⟩

theorem a48762 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48762 ⟨trivial, a48761, trivial⟩

theorem a48763 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1219.g48763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48764 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1219.g48764 ⟨a48763, a48762, trivial, trivial, trivial, trivial⟩

theorem a48765 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1219.g48765 ⟨a48764, trivial, trivial⟩

theorem a48766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1219.g48766 ⟨trivial, trivial, trivial⟩

theorem a48767 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48767 ⟨trivial, a48766, trivial⟩

theorem a48768 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1219.g48768 ⟨trivial, a48767, trivial, trivial⟩

theorem a48769 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48769 ⟨trivial, a48768, trivial⟩

theorem a48770 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1219.g48770 ⟨trivial, a48769, trivial, trivial, trivial⟩

theorem a48771 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1219.g48771 ⟨a48770, a48765, trivial⟩

theorem a48772 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1219.g48772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48773 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1219.g48773 ⟨a48772, trivial, trivial⟩

theorem a48774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1219.g48774 ⟨trivial, trivial, a48773, trivial⟩

theorem a48775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1219.g48775 ⟨trivial, trivial, trivial⟩

theorem a48776 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48776 ⟨trivial, a48775, trivial⟩

theorem a48777 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1219.g48777 ⟨trivial, a48776, trivial, trivial⟩

theorem a48778 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1219.g48778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1219.g48779 ⟨a48778, trivial, trivial, trivial⟩

theorem a48780 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48780 ⟨trivial, a48779, trivial⟩

theorem a48781 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1219.g48781 ⟨trivial, a48780, a48777, trivial⟩

theorem a48782 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48782 ⟨trivial, a48781, trivial⟩

theorem a48783 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1219.g48783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48784 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48784 ⟨trivial, a48783, trivial⟩

theorem a48785 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1219.g48785 ⟨trivial, a48784, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48786 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1219.g48786 ⟨a48785, a48782, trivial, trivial, a48774, trivial⟩

theorem a48787 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1219.g48787 ⟨a48786, a48771, trivial⟩

theorem a48788 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48788 ⟨trivial, a48787, trivial⟩

theorem a48789 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1219.g48789 ⟨trivial, trivial, trivial⟩

theorem a48790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1219.g48790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48791 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1219.g48791 ⟨a48790, trivial, trivial⟩

theorem a48792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48792 ⟨trivial, a48791, trivial⟩

theorem a48793 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48793 ⟨trivial, a48792, trivial⟩

theorem a48794 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1219.g48794 ⟨trivial, trivial, trivial, trivial⟩

theorem a48795 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1219.g48795 ⟨trivial, a48794, trivial⟩

theorem a48796 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1219.g48796 ⟨trivial, a48795, trivial, trivial, trivial, trivial, trivial⟩

theorem a48797 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1219.g48797 ⟨a48796, a48793, a48789, trivial⟩

theorem a48798 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1219.g48798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48799 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1219.g48799 ⟨a48798, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
