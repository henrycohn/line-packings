module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0392
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0393
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0394
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0395
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0097

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a15680 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0392.g15680 ⟨trivial, trivial, trivial, trivial⟩

theorem a15681 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0392.g15681 ⟨trivial, trivial, trivial, trivial, trivial, a15680, trivial⟩

theorem a15682 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0392.g15682 ⟨a15681, a15679, a15676, trivial⟩

theorem a15683 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0392.g15683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0392.g15684 ⟨a15683, trivial, trivial⟩

theorem a15685 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15685 ⟨trivial, a15684, trivial⟩

theorem a15686 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0392.g15686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15687 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0392.g15687 ⟨a15686, a15685, trivial, trivial⟩

theorem a15688 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0392.g15688 ⟨trivial, trivial, trivial⟩

theorem a15689 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0392.g15689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15690 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0392.g15690 ⟨a15689, a15688, trivial, trivial⟩

theorem a15691 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15691 ⟨trivial, a15690, trivial⟩

theorem a15692 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0392.g15692 ⟨trivial, trivial, trivial⟩

theorem a15693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0392.g15693 ⟨trivial, a15692, trivial, trivial, trivial, trivial, trivial⟩

theorem a15694 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0392.g15694 ⟨a15693, a15691, a15687, trivial⟩

theorem a15695 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15695 ⟨trivial, a15694, trivial⟩

theorem a15696 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15696 ⟨trivial, a15695, trivial⟩

theorem a15697 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0392.g15697 ⟨trivial, trivial, trivial⟩

theorem a15698 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0392.g15698 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15699 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0392.g15699 ⟨a15698, a15697, trivial⟩

theorem a15700 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0392.g15700 ⟨trivial, trivial, trivial⟩

theorem a15701 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15701 ⟨trivial, a15700, trivial⟩

theorem a15702 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0392.g15702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15703 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0392.g15703 ⟨a15702, a15701, a15699, trivial⟩

theorem a15704 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15704 ⟨trivial, a15703, trivial⟩

theorem a15705 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0392.g15705 ⟨trivial, trivial, trivial, trivial⟩

theorem a15706 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0392.g15706 ⟨trivial, trivial, trivial, a15705, trivial⟩

theorem a15707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0392.g15707 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0392.g15708 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15709 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15709 ⟨trivial, a15708, trivial⟩

theorem a15710 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0392.g15710 ⟨trivial, a15709, trivial, a15707, trivial⟩

theorem a15711 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0392.g15711 ⟨a15710, trivial⟩

theorem a15712 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15712 ⟨trivial, a15711, trivial⟩

theorem a15713 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0392.g15713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15714 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0392.g15714 ⟨trivial, a15713, trivial⟩

theorem a15715 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0392.g15715 ⟨trivial, a15714, a15712, trivial, trivial, trivial, a15706, trivial⟩

theorem a15716 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0392.g15716 ⟨a15715, a15704, a15696, trivial, trivial, trivial, a15682, trivial⟩

theorem a15717 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0392.g15717 ⟨a15716, a15670, a15647, trivial, trivial, a15620, trivial⟩

theorem a15718 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0392.g15718 ⟨a15717, trivial, trivial⟩

theorem a15719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0392.g15719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15720 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0393.g15720 ⟨a15719, trivial⟩

theorem a15721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0393.g15721 ⟨a15720, trivial, trivial⟩

theorem a15722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15722 ⟨trivial, a15721, trivial⟩

theorem a15723 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15723 ⟨trivial, a15722, trivial⟩

theorem a15724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15724 ⟨trivial, a15723, trivial⟩

theorem a15725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0393.g15725 ⟨trivial, trivial, trivial⟩

theorem a15726 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0393.g15726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0393.g15727 ⟨a15726, trivial, trivial, a15725, trivial⟩

theorem a15728 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0393.g15728 ⟨a15727, a15724, trivial⟩

theorem a15729 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0393.g15729 ⟨trivial, trivial, trivial, trivial⟩

theorem a15730 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0393.g15730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15731 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0393.g15731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a15730, trivial⟩

theorem a15732 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0393.g15732 ⟨a15731, trivial, trivial, trivial, a15729, trivial⟩

theorem a15733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0393.g15733 ⟨a15732, a15728, trivial⟩

theorem a15734 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15734 ⟨trivial, a15733, trivial⟩

theorem a15735 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0393.g15735 ⟨trivial, trivial, trivial⟩

theorem a15736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0393.g15736 ⟨trivial, trivial, a15735, trivial⟩

theorem a15737 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0393.g15737 ⟨trivial, trivial, trivial⟩

theorem a15738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0393.g15738 ⟨trivial, trivial, trivial, trivial⟩

theorem a15739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15739 ⟨trivial, a15738, trivial⟩

theorem a15740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15740 ⟨trivial, a15739, trivial⟩

theorem a15741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15741 ⟨trivial, a15740, trivial⟩

theorem a15742 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15742 ⟨trivial, a15741, trivial⟩

theorem a15743 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0393.g15743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15744 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0393.g15744 ⟨a15743, trivial, a15742, trivial⟩

theorem a15745 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15745 ⟨trivial, a15744, trivial⟩

theorem a15746 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0393.g15746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15747 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15747 ⟨trivial, a15746, trivial⟩

theorem a15748 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0393.g15748 ⟨trivial, a15747, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15749 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0393.g15749 ⟨a15748, a15745, trivial, trivial, a15737, trivial, trivial, a15736, trivial⟩

theorem a15750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0393.g15750 ⟨a15749, a15734, trivial, trivial⟩

theorem a15751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0393.g15751 ⟨trivial, trivial, trivial⟩

theorem a15752 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0393.g15752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15753 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0393.g15753 ⟨a15752, trivial, trivial, trivial, trivial⟩

theorem a15754 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0393.g15754 ⟨a15753, a15751, trivial⟩

theorem a15755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0393.g15755 ⟨trivial, trivial, trivial, trivial⟩

theorem a15756 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0393.g15756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15757 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0393.g15757 ⟨a15756, trivial, trivial, trivial, a15755, trivial⟩

theorem a15758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0393.g15758 ⟨a15757, a15754, trivial⟩

theorem a15759 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0393.g15759 ⟨trivial, a15758, trivial⟩

theorem a15760 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0394.g15760 ⟨trivial, trivial, trivial⟩

theorem a15761 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0394.g15761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15762 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0394.g15762 ⟨a15761, trivial, a15760, trivial⟩

theorem a15763 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15763 ⟨trivial, a15762, trivial⟩

theorem a15764 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0394.g15764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15765 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0394.g15765 ⟨a15764, a15763, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15766 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0394.g15766 ⟨a15765, a15759, trivial, trivial⟩

theorem a15767 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15767 ⟨trivial, a15766, trivial⟩

theorem a15768 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0394.g15768 ⟨trivial, trivial, trivial⟩

theorem a15769 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0394.g15769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0394.g15770 ⟨a15769, trivial, a15768, trivial⟩

theorem a15771 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15771 ⟨trivial, a15770, trivial⟩

theorem a15772 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0394.g15772 ⟨trivial, trivial, trivial⟩

theorem a15773 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0394.g15773 ⟨trivial, a15772, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15774 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0394.g15774 ⟨a15773, a15771, trivial, trivial, trivial⟩

theorem a15775 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0394.g15775 ⟨trivial, trivial, trivial, trivial⟩

theorem a15776 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15776 ⟨trivial, a15775, trivial⟩

theorem a15777 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0394.g15777 ⟨trivial, a15776, trivial, trivial, trivial⟩

theorem a15778 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15778 ⟨trivial, a15777, trivial⟩

theorem a15779 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15779 ⟨trivial, a15778, trivial⟩

theorem a15780 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0394.g15780 ⟨trivial, trivial, trivial⟩

theorem a15781 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0394.g15781 ⟨trivial, trivial, a15780, trivial⟩

theorem a15782 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15782 ⟨trivial, a15781, trivial⟩

theorem a15783 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0394.g15783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15784 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0394.g15784 ⟨a15783, a15782, trivial, trivial, trivial⟩

theorem a15785 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15785 ⟨trivial, a15784, trivial⟩

theorem a15786 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0394.g15786 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15787 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0394.g15787 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15788 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15788 ⟨trivial, a15787, trivial⟩

theorem a15789 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0394.g15789 ⟨trivial, a15788, trivial⟩

theorem a15790 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0394.g15790 ⟨trivial, trivial, a15789, trivial, trivial, trivial, trivial, a15786, trivial⟩

theorem a15791 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0394.g15791 ⟨a15790, a15785, a15779, trivial, trivial, trivial, a15774, trivial⟩

theorem a15792 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0394.g15792 ⟨a15791, a15767, trivial, trivial, a15750, trivial⟩

theorem a15793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0394.g15793 ⟨a15792, a15718, trivial⟩

theorem a15794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0394.g15794 ⟨trivial, trivial, trivial⟩

theorem a15795 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0394.g15795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15796 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0394.g15796 ⟨a15795, trivial, trivial, trivial, trivial, a15794, trivial⟩

theorem a15797 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0394.g15797 ⟨a15796, trivial, trivial⟩

theorem a15798 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0394.g15798 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15799 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0394.g15799 ⟨a15798, a15797, trivial⟩

theorem a15800 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15800 ⟨trivial, a15799, trivial⟩

theorem a15801 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0395.g15801 ⟨a15800, a15793, trivial⟩

theorem a15802 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0395.g15802 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15803 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0395.g15803 ⟨a15802, trivial⟩

theorem a15804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0395.g15804 ⟨trivial, a15803, trivial, trivial, trivial⟩

theorem a15805 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0395.g15805 ⟨trivial, trivial, a15804, trivial⟩

theorem a15806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0395.g15806 ⟨trivial, trivial, trivial⟩

theorem a15807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0395.g15807 ⟨trivial, a15806, a15805, trivial⟩

theorem a15808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15808 ⟨trivial, a15807, trivial⟩

theorem a15809 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15809 ⟨trivial, a15808, trivial⟩

theorem a15810 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0395.g15810 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0395.g15811 ⟨a15810, a15809, trivial⟩

theorem a15812 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0395.g15812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15813 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0395.g15813 ⟨trivial, trivial, trivial, a15812, trivial⟩

theorem a15814 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0395.g15814 ⟨trivial, trivial, trivial⟩

theorem a15815 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15815 ⟨trivial, a15814, trivial⟩

theorem a15816 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15816 ⟨trivial, a15815, trivial⟩

theorem a15817 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0395.g15817 ⟨trivial, a15816, trivial, trivial, trivial⟩

theorem a15818 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0395.g15818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0395.g15819 ⟨trivial, trivial, a15818, trivial⟩

theorem a15820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0395.g15820 ⟨trivial, trivial, a15819, trivial⟩

theorem a15821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0395.g15821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0395.g15822 ⟨a15821, a15820, trivial⟩

theorem a15823 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15823 ⟨trivial, a15822, trivial⟩

theorem a15824 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0395.g15824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15825 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0395.g15825 ⟨a15824, a15823, trivial⟩

theorem a15826 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15826 ⟨trivial, a15825, trivial⟩

theorem a15827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0395.g15827 ⟨trivial, trivial, trivial, trivial⟩

theorem a15828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15828 ⟨trivial, a15827, trivial⟩

theorem a15829 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15829 ⟨trivial, a15828, trivial⟩

theorem a15830 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0395.g15830 ⟨trivial, trivial, a15829, trivial⟩

theorem a15831 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0395.g15831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15832 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0395.g15832 ⟨trivial, trivial, trivial, a15831, trivial⟩

theorem a15833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0395.g15833 ⟨trivial, trivial, trivial⟩

theorem a15834 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15834 ⟨trivial, a15833, trivial⟩

theorem a15835 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0395.g15835 ⟨trivial, trivial, a15834, trivial⟩

theorem a15836 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0395.g15836 ⟨trivial, a15835, trivial⟩

theorem a15837 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0395.g15837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15838 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0395.g15838 ⟨a15837, a15836, trivial, trivial, a15832, trivial, trivial, trivial, a15830, trivial⟩

theorem a15839 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0395.g15839 ⟨a15838, a15826, a15817, a15813, trivial, trivial, a15811, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
