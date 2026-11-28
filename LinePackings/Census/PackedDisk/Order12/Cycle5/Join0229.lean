module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0916
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0917
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0918
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0919
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0228

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a36640 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36640 ⟨trivial, a36639, trivial⟩

theorem a36641 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0916.g36641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36642 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0916.g36642 ⟨a36641, trivial, trivial⟩

theorem a36643 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0916.g36643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0916.g36644 ⟨a36643, trivial, a36642, trivial⟩

theorem a36645 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0916.g36645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0916.g36646 ⟨a36645, trivial, trivial⟩

theorem a36647 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36647 ⟨trivial, a36646, trivial⟩

theorem a36648 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0916.g36648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36649 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0916.g36649 ⟨a36648, a36647, trivial, trivial⟩

theorem a36650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0916.g36650 ⟨trivial, trivial, trivial⟩

theorem a36651 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36651 ⟨trivial, a36650, trivial⟩

theorem a36652 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0916.g36652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36653 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0916.g36653 ⟨a36652, a36651, trivial, trivial⟩

theorem a36654 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36654 ⟨trivial, a36653, trivial⟩

theorem a36655 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0916.g36655 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36656 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0916.g36656 ⟨a36655, a36654, a36649, trivial⟩

theorem a36657 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36657 ⟨trivial, a36656, trivial⟩

theorem a36658 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0916.g36658 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36659 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0916.g36659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36660 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36660 ⟨trivial, a36659, trivial⟩

theorem a36661 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block0916.g36661 ⟨trivial, a36660, trivial, trivial, trivial, trivial, trivial, trivial, a36658, trivial⟩

theorem a36662 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0916.g36662 ⟨a36661, a36657, trivial, trivial, trivial, a36644, trivial⟩

theorem a36663 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0916.g36663 ⟨a36662, a36640, trivial, trivial⟩

theorem a36664 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0916.g36664 ⟨trivial, trivial, trivial, trivial⟩

theorem a36665 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0916.g36665 ⟨a36664, trivial⟩

theorem a36666 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0916.g36666 ⟨a36665, a36663, trivial⟩

theorem a36667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0916.g36667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36668 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0916.g36668 ⟨a36667, trivial, trivial⟩

theorem a36669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36669 ⟨trivial, a36668, trivial⟩

theorem a36670 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36670 ⟨trivial, a36669, trivial⟩

theorem a36671 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0916.g36671 ⟨trivial, trivial, trivial, trivial⟩

theorem a36672 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36672 ⟨trivial, a36671, trivial⟩

theorem a36673 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0916.g36673 ⟨trivial, a36672, trivial, trivial, trivial, trivial, trivial⟩

theorem a36674 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0916.g36674 ⟨a36673, a36670, trivial, trivial⟩

theorem a36675 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0916.g36675 ⟨trivial, trivial, trivial, trivial⟩

theorem a36676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0916.g36676 ⟨trivial, trivial, trivial, trivial⟩

theorem a36677 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0916.g36677 ⟨trivial, trivial, trivial, trivial⟩

theorem a36678 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0916.g36678 ⟨trivial, a36677, trivial⟩

theorem a36679 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0916.g36679 ⟨trivial, a36678, a36676, trivial⟩

theorem a36680 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0917.g36680 ⟨trivial, trivial, trivial, trivial⟩

theorem a36681 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0917.g36681 ⟨trivial, trivial, trivial, trivial⟩

theorem a36682 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0917.g36682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36683 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 46 Block0917.g36683 ⟨a36682, trivial, a36681, trivial, trivial, trivial, a36680, trivial⟩

theorem a36684 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0917.g36684 ⟨a36683, a36679, trivial, trivial⟩

theorem a36685 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0917.g36685 ⟨trivial, trivial, trivial, trivial⟩

theorem a36686 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36686 ⟨trivial, a36685, trivial⟩

theorem a36687 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0917.g36687 ⟨trivial, a36686, trivial, trivial, trivial⟩

theorem a36688 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0917.g36688 ⟨trivial, trivial, trivial, trivial⟩

theorem a36689 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0917.g36689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36690 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36690 ⟨trivial, a36689, trivial⟩

theorem a36691 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0917.g36691 ⟨trivial, a36690, a36688, trivial, trivial, a36687, trivial⟩

theorem a36692 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0917.g36692 ⟨a36691, trivial, a36684, trivial⟩

theorem a36693 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36693 ⟨trivial, a36692, trivial⟩

theorem a36694 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0917.g36694 ⟨trivial, trivial, trivial, trivial⟩

theorem a36695 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0917.g36695 ⟨trivial, trivial, trivial, a36694, trivial⟩

theorem a36696 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0917.g36696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36697 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0917.g36697 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36698 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36698 ⟨trivial, a36697, trivial⟩

theorem a36699 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0917.g36699 ⟨trivial, a36698, trivial, a36696, trivial⟩

theorem a36700 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36700 ⟨trivial, a36699, trivial⟩

theorem a36701 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0917.g36701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36702 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0917.g36702 ⟨a36701, a36700, trivial, trivial, trivial, trivial, a36695, trivial⟩

theorem a36703 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0917.g36703 ⟨a36702, a36693, a36675, trivial, trivial⟩

theorem a36704 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0917.g36704 ⟨a36703, trivial⟩

theorem a36705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0917.g36705 ⟨trivial, trivial, trivial, trivial⟩

theorem a36706 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0917.g36706 ⟨trivial, a36705, trivial, trivial⟩

theorem a36707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0917.g36707 ⟨trivial, trivial, a36706, trivial⟩

theorem a36708 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36708 ⟨trivial, a36707, trivial⟩

theorem a36709 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0917.g36709 ⟨trivial, a36708, trivial, trivial, trivial⟩

theorem a36710 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0917.g36710 ⟨a36709, trivial⟩

theorem a36711 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0917.g36711 ⟨a36710, a36704, trivial, trivial, a36674, trivial⟩

theorem a36712 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0917.g36712 ⟨a36711, a36666, trivial, a36610, trivial⟩

theorem a36713 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0917.g36713 ⟨a36712, trivial, trivial⟩

theorem a36714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0917.g36714 ⟨a36713, a36593, trivial⟩

theorem a36715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0917.g36715 ⟨trivial, trivial, trivial⟩

theorem a36716 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0917.g36716 ⟨trivial, trivial, trivial⟩

theorem a36717 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36717 ⟨trivial, a36716, trivial⟩

theorem a36718 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0917.g36718 ⟨trivial, a36717, trivial⟩

theorem a36719 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0917.g36719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36720 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0918.g36720 ⟨a36719, a36718, trivial, trivial⟩

theorem a36721 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36721 ⟨trivial, a36720, trivial⟩

theorem a36722 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36722 ⟨trivial, a36721, trivial⟩

theorem a36723 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0918.g36723 ⟨trivial, trivial, trivial⟩

theorem a36724 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36724 ⟨trivial, a36723, trivial⟩

theorem a36725 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0918.g36725 ⟨trivial, a36724, trivial, trivial, trivial⟩

theorem a36726 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0918.g36726 ⟨trivial, trivial, a36725, trivial⟩

theorem a36727 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36727 ⟨trivial, a36726, trivial⟩

theorem a36728 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0918.g36728 ⟨trivial, a36727, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36729 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0918.g36729 ⟨a36728, a36722, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36730 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0918.g36730 ⟨a36729, trivial, trivial, a36715, trivial⟩

theorem a36731 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0918.g36731 ⟨a36730, trivial, trivial⟩

theorem a36732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0918.g36732 ⟨trivial, trivial, trivial⟩

theorem a36733 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36733 ⟨trivial, a36732, trivial⟩

theorem a36734 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0918.g36734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36735 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0918.g36735 ⟨a36734, trivial, trivial, trivial, trivial, trivial⟩

theorem a36736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0918.g36736 ⟨a36735, a36733, trivial, trivial⟩

theorem a36737 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0918.g36737 ⟨trivial, trivial, trivial⟩

theorem a36738 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0918.g36738 ⟨trivial, a36737, trivial, trivial⟩

theorem a36739 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36739 ⟨trivial, a36738, trivial⟩

theorem a36740 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36740 ⟨trivial, a36739, trivial⟩

theorem a36741 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0918.g36741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36742 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0918.g36742 ⟨a36741, a36740, trivial, trivial, trivial, trivial⟩

theorem a36743 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0918.g36743 ⟨a36742, trivial, trivial⟩

theorem a36744 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36744 ⟨trivial, a36743, trivial⟩

theorem a36745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0918.g36745 ⟨trivial, trivial, trivial⟩

theorem a36746 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36746 ⟨trivial, a36745, trivial⟩

theorem a36747 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0918.g36747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36748 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0918.g36748 ⟨a36747, a36746, trivial, trivial⟩

theorem a36749 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0918.g36749 ⟨trivial, a36748, trivial⟩

theorem a36750 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0918.g36750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36751 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block0918.g36751 ⟨a36750, a36749, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36752 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0918.g36752 ⟨a36751, a36744, trivial, trivial, a36736, trivial⟩

theorem a36753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0918.g36753 ⟨a36752, a36731, trivial⟩

theorem a36754 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0918.g36754 ⟨trivial, trivial, trivial⟩

theorem a36755 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0918.g36755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0918.g36756 ⟨a36755, a36754, trivial, trivial, trivial, trivial⟩

theorem a36757 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0918.g36757 ⟨a36756, trivial, trivial⟩

theorem a36758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0918.g36758 ⟨trivial, trivial, trivial, trivial⟩

theorem a36759 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0918.g36759 ⟨trivial, trivial, trivial⟩

theorem a36760 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0919.g36760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36761 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0919.g36761 ⟨a36760, a36759, trivial, trivial, a36758, trivial⟩

theorem a36762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0919.g36762 ⟨a36761, trivial, trivial⟩

theorem a36763 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36763 ⟨trivial, a36762, trivial⟩

theorem a36764 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0919.g36764 ⟨trivial, trivial, trivial, trivial⟩

theorem a36765 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36765 ⟨trivial, a36764, trivial⟩

theorem a36766 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0919.g36766 ⟨trivial, a36765, trivial, trivial, trivial, trivial, trivial⟩

theorem a36767 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0919.g36767 ⟨a36766, a36763, a36757, trivial⟩

theorem a36768 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0919.g36768 ⟨trivial, trivial, trivial⟩

theorem a36769 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36769 ⟨trivial, a36768, trivial⟩

theorem a36770 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0919.g36770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36771 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0919.g36771 ⟨a36770, trivial, trivial, trivial, a36769, trivial⟩

theorem a36772 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0919.g36772 ⟨a36771, trivial, trivial⟩

theorem a36773 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0919.g36773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0919.g36774 ⟨a36773, trivial, trivial, trivial⟩

theorem a36775 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0919.g36775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36776 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0919.g36776 ⟨a36775, trivial, trivial, trivial, a36774, trivial⟩

theorem a36777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0919.g36777 ⟨a36776, a36772, trivial⟩

theorem a36778 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36778 ⟨trivial, a36777, trivial⟩

theorem a36779 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0919.g36779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36780 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0919.g36780 ⟨a36779, trivial, trivial⟩

theorem a36781 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0919.g36781 ⟨trivial, trivial, a36780, trivial⟩

theorem a36782 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36782 ⟨trivial, a36781, trivial⟩

theorem a36783 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0919.g36783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36784 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0919.g36784 ⟨a36783, a36782, trivial, trivial, trivial, trivial, trivial⟩

theorem a36785 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0919.g36785 ⟨a36784, a36778, trivial, trivial⟩

theorem a36786 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0919.g36786 ⟨trivial, trivial, trivial⟩

theorem a36787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36787 ⟨trivial, a36786, trivial⟩

theorem a36788 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0919.g36788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0919.g36789 ⟨a36788, trivial, trivial, trivial, a36787, trivial⟩

theorem a36790 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0919.g36790 ⟨a36789, trivial, trivial⟩

theorem a36791 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0919.g36791 ⟨trivial, trivial, trivial, trivial⟩

theorem a36792 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0919.g36792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36793 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0919.g36793 ⟨a36792, trivial, trivial, trivial, a36791, trivial⟩

theorem a36794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0919.g36794 ⟨a36793, a36790, trivial⟩

theorem a36795 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0919.g36795 ⟨trivial, a36794, trivial⟩

theorem a36796 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0919.g36796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a36797 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0919.g36797 ⟨a36796, trivial, trivial⟩

theorem a36798 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0919.g36798 ⟨trivial, trivial, a36797, trivial⟩

theorem a36799 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0919.g36799 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
