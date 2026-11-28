module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0392
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0393
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0394
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0395
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0097

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a15680 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15680 ⟨trivial, trivial, trivial, trivial⟩

theorem a15681 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0392.g15681 ⟨trivial, a15680, trivial⟩

theorem a15682 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0392.g15682 ⟨trivial, trivial, a15681, trivial⟩

theorem a15683 : GoodAt (mkPar 10 4) tab10 [3, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15683 ⟨trivial, trivial, trivial, trivial⟩

theorem a15684 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15684 ⟨trivial, trivial, trivial, trivial⟩

theorem a15685 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15685 ⟨trivial, trivial, trivial, trivial⟩

theorem a15686 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0392.g15686 ⟨trivial, a15685, trivial⟩

theorem a15687 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0392.g15687 ⟨trivial, a15686, trivial, a15684, trivial⟩

theorem a15688 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0392.g15688 ⟨trivial, a15687, trivial⟩

theorem a15689 : GoodAt (mkPar 10 4) tab10 [5, 5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0392.g15689 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15690 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0392.g15690 ⟨a15689, a15688, a15683, trivial, trivial, a15682, trivial⟩

theorem a15691 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 2 Block0392.g15691 ⟨a15690, a15679, a15664, a15661, trivial, a15660, trivial⟩

theorem a15692 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0392.g15692 ⟨a15691, a15647, a15601, trivial, trivial⟩

theorem a15693 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0392.g15693 ⟨trivial, trivial, trivial⟩

theorem a15694 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0392.g15694 ⟨trivial, trivial, trivial, trivial, a15693, trivial⟩

theorem a15695 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0392.g15695 ⟨a15694, trivial, trivial⟩

theorem a15696 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0392.g15696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15697 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0392.g15697 ⟨a15696, trivial, trivial, trivial⟩

theorem a15698 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0392.g15698 ⟨trivial, trivial, trivial⟩

theorem a15699 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0392.g15699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15700 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0392.g15700 ⟨trivial, trivial, trivial, trivial, trivial, a15699, trivial⟩

theorem a15701 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0392.g15701 ⟨a15700, a15698, trivial, trivial, a15697, trivial⟩

theorem a15702 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0392.g15702 ⟨a15701, a15695, trivial⟩

theorem a15703 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0392.g15703 ⟨trivial, a15702, trivial⟩

theorem a15704 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15704 ⟨trivial, trivial, trivial, trivial⟩

theorem a15705 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0392.g15705 ⟨a15704, a15703, trivial⟩

theorem a15706 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0392.g15706 ⟨trivial, trivial, trivial⟩

theorem a15707 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15707 ⟨trivial, trivial, trivial, trivial⟩

theorem a15708 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0392.g15708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15709 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0392.g15709 ⟨a15708, a15707, trivial⟩

theorem a15710 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15710 ⟨trivial, trivial, trivial, trivial⟩

theorem a15711 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0392.g15711 ⟨trivial, trivial, trivial, trivial, trivial, a15710, trivial⟩

theorem a15712 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0392.g15712 ⟨a15711, trivial, trivial, trivial, a15709, trivial⟩

theorem a15713 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0392.g15713 ⟨a15712, a15706, trivial⟩

theorem a15714 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0392.g15714 ⟨trivial, trivial, trivial⟩

theorem a15715 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0392.g15715 ⟨trivial, trivial, trivial⟩

theorem a15716 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0392.g15716 ⟨trivial, a15715, trivial⟩

theorem a15717 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15717 ⟨trivial, trivial, trivial, trivial⟩

theorem a15718 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0392.g15718 ⟨trivial, trivial, trivial, trivial⟩

theorem a15719 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0392.g15719 ⟨trivial, a15718, trivial⟩

theorem a15720 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0393.g15720 ⟨trivial, a15719, trivial, trivial, trivial, trivial, a15717, trivial⟩

theorem a15721 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0393.g15721 ⟨a15720, a15716, a15714, trivial⟩

theorem a15722 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15722 ⟨trivial, trivial, trivial, trivial⟩

theorem a15723 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15723 ⟨trivial, trivial, trivial, trivial⟩

theorem a15724 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15724 ⟨trivial, a15723, trivial⟩

theorem a15725 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0393.g15725 ⟨trivial, a15724, a15722, trivial⟩

theorem a15726 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0393.g15726 ⟨trivial, trivial, trivial⟩

theorem a15727 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0393.g15727 ⟨trivial, a15726, trivial, trivial, trivial⟩

theorem a15728 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15728 ⟨trivial, trivial, trivial, trivial⟩

theorem a15729 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block0393.g15729 ⟨trivial, trivial, a15728, trivial, trivial, trivial, a15727, trivial⟩

theorem a15730 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block0393.g15730 ⟨a15729, trivial, a15725, trivial, trivial, a15721, trivial⟩

theorem a15731 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0393.g15731 ⟨a15730, a15713, trivial⟩

theorem a15732 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15732 ⟨trivial, a15731, trivial⟩

theorem a15733 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0393.g15733 ⟨trivial, trivial, trivial⟩

theorem a15734 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0393.g15734 ⟨a15733, trivial⟩

theorem a15735 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0393.g15735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15736 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0393.g15736 ⟨a15735, a15734, trivial⟩

theorem a15737 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15737 ⟨trivial, trivial, trivial, trivial⟩

theorem a15738 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0393.g15738 ⟨trivial, trivial, trivial, trivial, trivial, a15737, trivial⟩

theorem a15739 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0393.g15739 ⟨a15738, trivial, a15736, trivial⟩

theorem a15740 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15740 ⟨trivial, trivial, trivial, trivial⟩

theorem a15741 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15741 ⟨trivial, trivial, trivial, trivial⟩

theorem a15742 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15742 ⟨trivial, a15741, trivial⟩

theorem a15743 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0393.g15743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15744 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0393.g15744 ⟨a15743, a15742, a15740, trivial⟩

theorem a15745 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15745 ⟨trivial, a15744, trivial⟩

theorem a15746 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15746 ⟨trivial, a15745, trivial⟩

theorem a15747 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0393.g15747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15748 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0393.g15748 ⟨a15747, trivial, trivial⟩

theorem a15749 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15749 ⟨trivial, trivial, trivial, trivial⟩

theorem a15750 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0393.g15750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15749, trivial⟩

theorem a15751 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0393.g15751 ⟨a15750, trivial, a15748, trivial⟩

theorem a15752 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15752 ⟨trivial, a15751, trivial⟩

theorem a15753 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0393.g15753 ⟨trivial, trivial, trivial, trivial⟩

theorem a15754 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0393.g15754 ⟨trivial, trivial, trivial, a15753, trivial⟩

theorem a15755 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0393.g15755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15756 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15756 ⟨trivial, a15755, trivial⟩

theorem a15757 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15757 ⟨trivial, a15756, trivial⟩

theorem a15758 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0393.g15758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15759 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0393.g15759 ⟨trivial, a15758, trivial⟩

theorem a15760 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0394.g15760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15761 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block0394.g15761 ⟨a15760, a15759, a15757, trivial, trivial, trivial, a15754, trivial⟩

theorem a15762 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block0394.g15762 ⟨a15761, a15752, a15746, trivial, trivial, trivial, a15739, trivial⟩

theorem a15763 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0394.g15763 ⟨a15762, a15732, a15705, trivial, trivial⟩

theorem a15764 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0394.g15764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15765 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0394.g15765 ⟨trivial, a15764, trivial⟩

theorem a15766 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0394.g15766 ⟨a15765, a15763, trivial⟩

theorem a15767 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0394.g15767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15768 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0394.g15768 ⟨trivial, trivial, trivial, a15767, trivial⟩

theorem a15769 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0394.g15769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15770 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0394.g15770 ⟨a15769, trivial, trivial⟩

theorem a15771 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0394.g15771 ⟨trivial, a15770, trivial⟩

theorem a15772 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0394.g15772 ⟨trivial, a15771, trivial, trivial, trivial⟩

theorem a15773 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15773 ⟨trivial, trivial, trivial, trivial⟩

theorem a15774 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0394.g15774 ⟨trivial, trivial, a15773, trivial⟩

theorem a15775 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0394.g15775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15776 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0394.g15776 ⟨a15775, a15774, trivial⟩

theorem a15777 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15777 ⟨trivial, trivial, trivial, trivial⟩

theorem a15778 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0394.g15778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15777, trivial⟩

theorem a15779 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0394.g15779 ⟨a15778, a15776, trivial⟩

theorem a15780 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0394.g15780 ⟨trivial, a15779, trivial⟩

theorem a15781 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15781 ⟨trivial, trivial, trivial, trivial⟩

theorem a15782 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0394.g15782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15783 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0394.g15783 ⟨trivial, trivial, trivial⟩

theorem a15784 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0394.g15784 ⟨trivial, trivial, a15783, trivial⟩

theorem a15785 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0394.g15785 ⟨trivial, a15784, trivial⟩

theorem a15786 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0394.g15786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15787 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 110 Block0394.g15787 ⟨a15786, a15785, trivial, trivial, a15782, trivial, trivial, trivial, a15781, trivial⟩

theorem a15788 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0394.g15788 ⟨a15787, a15780, a15772, a15768, trivial, trivial⟩

theorem a15789 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0394.g15789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15790 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0394.g15790 ⟨trivial, trivial, a15789, trivial⟩

theorem a15791 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15791 ⟨trivial, trivial, trivial, trivial⟩

theorem a15792 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15792 ⟨trivial, trivial, trivial, trivial⟩

theorem a15793 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0394.g15793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15794 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0394.g15794 ⟨a15793, a15792, trivial⟩

theorem a15795 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15795 ⟨trivial, trivial, trivial, trivial⟩

theorem a15796 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0394.g15796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15795, trivial⟩

theorem a15797 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0394.g15797 ⟨a15796, trivial, a15794, trivial⟩

theorem a15798 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0394.g15798 ⟨trivial, a15797, trivial⟩

theorem a15799 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0394.g15799 ⟨trivial, trivial, trivial, trivial⟩

theorem a15800 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0395.g15800 ⟨trivial, trivial, trivial, a15799, trivial⟩

theorem a15801 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15801 ⟨trivial, a15800, trivial⟩

theorem a15802 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block0395.g15802 ⟨trivial, a15801, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15803 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 5 Block0395.g15803 ⟨a15802, a15798, trivial, a15791, trivial, trivial⟩

theorem a15804 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15804 ⟨trivial, a15803, trivial⟩

theorem a15805 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0395.g15805 ⟨trivial, trivial, trivial, trivial⟩

theorem a15806 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15806 ⟨trivial, a15805, trivial⟩

theorem a15807 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0395.g15807 ⟨trivial, a15806, trivial, trivial, trivial, trivial, trivial⟩

theorem a15808 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0395.g15808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15809 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15809 ⟨trivial, a15808, trivial⟩

theorem a15810 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0395.g15810 ⟨trivial, a15809, trivial, trivial, trivial, trivial, trivial⟩

theorem a15811 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15811 ⟨trivial, a15810, trivial⟩

theorem a15812 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0395.g15812 ⟨trivial, a15811, trivial, trivial, trivial, trivial, a15807, trivial⟩

theorem a15813 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0395.g15813 ⟨a15812, a15804, a15790, trivial, trivial, a15788, trivial⟩

theorem a15814 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0395.g15814 ⟨a15813, a15766, a15692, trivial⟩

theorem a15815 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0395.g15815 ⟨trivial, trivial, trivial⟩

theorem a15816 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0395.g15816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15817 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0395.g15817 ⟨a15816, a15815, trivial⟩

theorem a15818 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15818 ⟨trivial, a15817, trivial⟩

theorem a15819 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0395.g15819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15820 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0395.g15820 ⟨a15819, a15818, trivial, trivial, trivial⟩

theorem a15821 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0395.g15821 ⟨trivial, trivial, trivial⟩

theorem a15822 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15822 ⟨trivial, a15821, trivial⟩

theorem a15823 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0395.g15823 ⟨trivial, a15822, trivial, trivial, trivial⟩

theorem a15824 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15824 ⟨trivial, a15823, trivial⟩

theorem a15825 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0395.g15825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15826 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0395.g15826 ⟨a15825, a15824, a15820, trivial⟩

theorem a15827 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15827 ⟨trivial, a15826, trivial⟩

theorem a15828 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0395.g15828 ⟨a15827, a15814, trivial⟩

theorem a15829 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0395.g15829 ⟨trivial, trivial, trivial⟩

theorem a15830 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0395.g15830 ⟨trivial, a15829, trivial⟩

theorem a15831 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0395.g15831 ⟨trivial, trivial, a15830, trivial⟩

theorem a15832 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0395.g15832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15833 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0395.g15833 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15834 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0395.g15834 ⟨a15833, trivial, trivial, a15832, trivial⟩

theorem a15835 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0395.g15835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15836 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0395.g15836 ⟨trivial, trivial, trivial, trivial⟩

theorem a15837 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0395.g15837 ⟨trivial, a15836, trivial, trivial, trivial, a15835, trivial⟩

theorem a15838 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0395.g15838 ⟨a15837, a15834, trivial⟩

theorem a15839 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0395.g15839 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
