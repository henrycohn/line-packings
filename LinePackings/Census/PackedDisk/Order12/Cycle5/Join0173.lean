module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0692
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0693
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0694
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0695
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0172

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a27680 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0692.g27680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a27679, trivial⟩

theorem a27681 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0692.g27681 ⟨a27680, trivial, trivial, trivial⟩

theorem a27682 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27682 ⟨trivial, a27681, trivial⟩

theorem a27683 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0692.g27683 ⟨trivial, a27682, trivial, a27678, trivial⟩

theorem a27684 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0692.g27684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27685 ⟨trivial, a27684, trivial⟩

theorem a27686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27686 ⟨trivial, a27685, trivial⟩

theorem a27687 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27687 ⟨trivial, a27686, trivial⟩

theorem a27688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0692.g27688 ⟨trivial, trivial, trivial, a27687, trivial⟩

theorem a27689 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0692.g27689 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27690 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0692.g27690 ⟨a27689, a27688, trivial⟩

theorem a27691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0692.g27691 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27692 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0692.g27692 ⟨trivial, trivial, trivial, a27691, trivial⟩

theorem a27693 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27693 ⟨trivial, a27692, trivial⟩

theorem a27694 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0692.g27694 ⟨trivial, trivial, a27693, trivial⟩

theorem a27695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0692.g27695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27696 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27696 ⟨trivial, a27695, trivial⟩

theorem a27697 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27697 ⟨trivial, a27696, trivial⟩

theorem a27698 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27698 ⟨trivial, a27697, trivial⟩

theorem a27699 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0692.g27699 ⟨trivial, trivial, trivial, trivial⟩

theorem a27700 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0692.g27700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27699, trivial⟩

theorem a27701 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0692.g27701 ⟨a27700, a27698, trivial, trivial, trivial, trivial, a27694, trivial⟩

theorem a27702 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0692.g27702 ⟨a27701, a27690, trivial, trivial⟩

theorem a27703 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27703 ⟨trivial, a27702, trivial⟩

theorem a27704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0692.g27704 ⟨trivial, trivial, trivial⟩

theorem a27705 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27705 ⟨trivial, a27704, trivial⟩

theorem a27706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0692.g27706 ⟨trivial, trivial, trivial, trivial, a27705, trivial⟩

theorem a27707 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0692.g27707 ⟨trivial, trivial, a27706, trivial⟩

theorem a27708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0692.g27708 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27709 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0692.g27709 ⟨trivial, trivial, trivial, a27708, trivial⟩

theorem a27710 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27710 ⟨trivial, a27709, trivial⟩

theorem a27711 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0692.g27711 ⟨trivial, trivial, a27710, trivial⟩

theorem a27712 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27712 ⟨trivial, a27711, trivial⟩

theorem a27713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0692.g27713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27714 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0692.g27714 ⟨a27713, trivial⟩

theorem a27715 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0692.g27715 ⟨trivial, trivial, a27714, trivial⟩

theorem a27716 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0692.g27716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27715, trivial⟩

theorem a27717 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0692.g27717 ⟨a27716, a27712, trivial, a27707, trivial, trivial⟩

theorem a27718 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0692.g27718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27719 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0692.g27719 ⟨trivial, a27718, trivial⟩

theorem a27720 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0693.g27720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27721 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0693.g27721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27722 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27722 ⟨trivial, a27721, trivial⟩

theorem a27723 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0693.g27723 ⟨trivial, a27722, trivial, a27720, trivial⟩

theorem a27724 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0693.g27724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27725 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0693.g27725 ⟨trivial, trivial, a27724, trivial⟩

theorem a27726 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0693.g27726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27727 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27727 ⟨trivial, a27726, trivial⟩

theorem a27728 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27728 ⟨trivial, a27727, trivial⟩

theorem a27729 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27729 ⟨trivial, a27728, trivial⟩

theorem a27730 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0693.g27730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27731 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0693.g27731 ⟨a27730, a27729, a27725, trivial, trivial⟩

theorem a27732 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27732 ⟨trivial, a27731, trivial⟩

theorem a27733 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0693.g27733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27734 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0693.g27734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27733, trivial⟩

theorem a27735 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 158 Block0693.g27735 ⟨a27734, a27732, trivial, a27723, a27719, trivial, trivial, trivial, trivial, a27717, trivial⟩

theorem a27736 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0693.g27736 ⟨a27735, a27703, a27683, a27676, a27664, trivial, trivial, a27663, trivial⟩

theorem a27737 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0693.g27737 ⟨a27736, a27624, trivial, trivial⟩

theorem a27738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0693.g27738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27739 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27739 ⟨trivial, a27738, trivial⟩

theorem a27740 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0693.g27740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27741 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0693.g27741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27740, trivial⟩

theorem a27742 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0693.g27742 ⟨a27741, a27739, trivial, trivial⟩

theorem a27743 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27743 ⟨trivial, a27742, trivial⟩

theorem a27744 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0693.g27744 ⟨a27743, a27737, trivial⟩

theorem a27745 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0693.g27745 ⟨trivial, trivial, trivial, trivial⟩

theorem a27746 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0693.g27746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 26 Block0693.g27747 ⟨trivial, trivial, a27746, trivial, a27745, trivial⟩

theorem a27748 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0693.g27748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27749 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0693.g27749 ⟨a27748, a27747, trivial⟩

theorem a27750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0693.g27750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27751 ⟨trivial, a27750, trivial⟩

theorem a27752 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0693.g27752 ⟨a27751, trivial⟩

theorem a27753 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27753 ⟨trivial, a27752, trivial⟩

theorem a27754 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0693.g27754 ⟨trivial, trivial, trivial, a27753, trivial⟩

theorem a27755 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27755 ⟨trivial, a27754, trivial⟩

theorem a27756 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0693.g27756 ⟨trivial, trivial, trivial, trivial⟩

theorem a27757 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0693.g27757 ⟨a27756, trivial⟩

theorem a27758 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0693.g27758 ⟨trivial, a27757, trivial⟩

theorem a27759 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0693.g27759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a27758, trivial⟩

theorem a27760 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0694.g27760 ⟨a27759, trivial, a27755, trivial, trivial⟩

theorem a27761 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0694.g27761 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27762 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27762 ⟨trivial, a27761, trivial⟩

theorem a27763 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0694.g27763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27764 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0694.g27764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0694.g27765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27766 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27766 ⟨trivial, a27765, trivial⟩

theorem a27767 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0694.g27767 ⟨trivial, trivial, a27766, trivial, trivial⟩

theorem a27768 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27768 ⟨trivial, a27767, trivial⟩

theorem a27769 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0694.g27769 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27770 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0694.g27770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27769, trivial⟩

theorem a27771 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 14 Block0694.g27771 ⟨a27770, a27768, a27764, a27763, a27762, trivial, trivial, trivial, a27760, trivial⟩

theorem a27772 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0694.g27772 ⟨a27771, trivial, a27749, trivial, trivial⟩

theorem a27773 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0694.g27773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27774 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0694.g27774 ⟨a27773, trivial, trivial, trivial, trivial⟩

theorem a27775 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27775 ⟨trivial, a27774, trivial⟩

theorem a27776 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0694.g27776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27777 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0694.g27777 ⟨a27776, a27775, trivial, trivial, trivial⟩

theorem a27778 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27778 ⟨trivial, a27777, trivial⟩

theorem a27779 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0694.g27779 ⟨trivial, a27778, trivial, trivial⟩

theorem a27780 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27780 ⟨trivial, a27779, trivial⟩

theorem a27781 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0694.g27781 ⟨trivial, trivial, trivial⟩

theorem a27782 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0694.g27782 ⟨trivial, trivial, trivial, trivial⟩

theorem a27783 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0694.g27783 ⟨trivial, trivial, trivial, trivial⟩

theorem a27784 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0694.g27784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a27783, trivial⟩

theorem a27785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0694.g27785 ⟨a27784, trivial, trivial, trivial⟩

theorem a27786 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27786 ⟨trivial, a27785, trivial⟩

theorem a27787 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0694.g27787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27788 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0694.g27788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27789 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27789 ⟨trivial, a27788, trivial⟩

theorem a27790 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0694.g27790 ⟨trivial, a27789, trivial, trivial, trivial, trivial, trivial, a27787, trivial⟩

theorem a27791 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0694.g27791 ⟨a27790, a27786, a27782, trivial, trivial⟩

theorem a27792 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27792 ⟨trivial, a27791, trivial⟩

theorem a27793 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0694.g27793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27794 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0694.g27794 ⟨a27793, a27792, a27781, trivial⟩

theorem a27795 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0694.g27795 ⟨trivial, trivial, trivial, trivial⟩

theorem a27796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0694.g27796 ⟨trivial, trivial, trivial, trivial, a27795, trivial⟩

theorem a27797 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0694.g27797 ⟨trivial, trivial, trivial, trivial⟩

theorem a27798 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0694.g27798 ⟨trivial, a27797, trivial⟩

theorem a27799 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0694.g27799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27800 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0695.g27800 ⟨a27799, a27798, a27796, trivial⟩

theorem a27801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0695.g27801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27802 ⟨trivial, a27801, trivial⟩

theorem a27803 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27803 ⟨trivial, a27802, trivial⟩

theorem a27804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27804 ⟨trivial, a27803, trivial⟩

theorem a27805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0695.g27805 ⟨trivial, trivial, trivial, a27804, trivial⟩

theorem a27806 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0695.g27806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27807 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0695.g27807 ⟨a27806, a27805, trivial⟩

theorem a27808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0695.g27808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27809 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0695.g27809 ⟨trivial, trivial, trivial, a27808, trivial⟩

theorem a27810 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27810 ⟨trivial, a27809, trivial⟩

theorem a27811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0695.g27811 ⟨trivial, trivial, a27810, trivial⟩

theorem a27812 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0695.g27812 ⟨trivial, trivial, trivial⟩

theorem a27813 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27813 ⟨trivial, a27812, trivial⟩

theorem a27814 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0695.g27814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27815 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0695.g27815 ⟨a27814, a27813, trivial, trivial, trivial, trivial, a27811, trivial⟩

theorem a27816 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0695.g27816 ⟨a27815, a27807, trivial, trivial⟩

theorem a27817 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27817 ⟨trivial, a27816, trivial⟩

theorem a27818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0695.g27818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27819 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27819 ⟨trivial, a27818, trivial⟩

theorem a27820 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0695.g27820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27821 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0695.g27821 ⟨a27820, trivial, a27819, trivial, trivial⟩

theorem a27822 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0695.g27822 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27823 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0695.g27823 ⟨trivial, trivial, a27822, trivial⟩

theorem a27824 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0695.g27824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27825 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0695.g27825 ⟨trivial, trivial, trivial, trivial⟩

theorem a27826 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0695.g27826 ⟨trivial, trivial, trivial⟩

theorem a27827 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27827 ⟨trivial, a27826, trivial⟩

theorem a27828 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27828 ⟨trivial, a27827, trivial⟩

theorem a27829 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0695.g27829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27830 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0695.g27830 ⟨a27829, a27828, a27825, trivial, trivial⟩

theorem a27831 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27831 ⟨trivial, a27830, trivial⟩

theorem a27832 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0695.g27832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27833 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0695.g27833 ⟨a27832, a27831, trivial, a27824, a27823, trivial, trivial, trivial, a27821, trivial⟩

theorem a27834 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0695.g27834 ⟨a27833, a27817, a27800, trivial, trivial⟩

theorem a27835 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0695.g27835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27836 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0695.g27836 ⟨trivial, a27835, trivial⟩

theorem a27837 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0695.g27837 ⟨a27836, a27834, trivial⟩

theorem a27838 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0695.g27838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27839 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0695.g27839 ⟨trivial, trivial, a27838, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
