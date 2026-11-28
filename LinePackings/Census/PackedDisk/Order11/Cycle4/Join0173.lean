module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0692
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0693
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0694
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0695
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0171
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0172

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a27680 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 254 Block0692.g27680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27679, trivial⟩

theorem a27681 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0692.g27681 ⟨a27680, a27678, a27676, trivial, a27675, trivial⟩

theorem a27682 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0692.g27682 ⟨a27681, a27670, trivial⟩

theorem a27683 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27683 ⟨trivial, a27682, trivial⟩

theorem a27684 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0692.g27684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27685 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0692.g27685 ⟨a27684, trivial, trivial⟩

theorem a27686 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0692.g27686 ⟨a27685, trivial⟩

theorem a27687 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27687 ⟨trivial, a27686, trivial⟩

theorem a27688 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0692.g27688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27689 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0692.g27689 ⟨a27688, a27687, trivial⟩

theorem a27690 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0692.g27690 ⟨trivial, trivial, trivial, trivial⟩

theorem a27691 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27691 ⟨trivial, a27690, trivial⟩

theorem a27692 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0692.g27692 ⟨trivial, trivial, trivial, trivial⟩

theorem a27693 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0692.g27693 ⟨trivial, trivial, trivial⟩

theorem a27694 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27694 ⟨trivial, a27693, trivial⟩

theorem a27695 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0692.g27695 ⟨trivial, trivial, trivial⟩

theorem a27696 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27696 ⟨trivial, a27695, trivial⟩

theorem a27697 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0692.g27697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27698 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0692.g27698 ⟨a27697, a27696, a27694, trivial⟩

theorem a27699 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27699 ⟨trivial, a27698, trivial⟩

theorem a27700 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0692.g27700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27701 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27701 ⟨trivial, a27700, trivial⟩

theorem a27702 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0692.g27702 ⟨trivial, a27701, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27703 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 18 Block0692.g27703 ⟨a27702, a27699, trivial, a27692, a27691, trivial, a27689, trivial⟩

theorem a27704 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0692.g27704 ⟨a27703, a27683, trivial, trivial⟩

theorem a27705 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0692.g27705 ⟨trivial, trivial, trivial, trivial⟩

theorem a27706 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27706 ⟨trivial, a27705, trivial⟩

theorem a27707 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0692.g27707 ⟨a27706, a27704, trivial⟩

theorem a27708 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0692.g27708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27709 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0692.g27709 ⟨a27708, trivial, trivial, trivial⟩

theorem a27710 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27710 ⟨trivial, a27709, trivial⟩

theorem a27711 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27711 ⟨trivial, a27710, trivial⟩

theorem a27712 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0692.g27712 ⟨trivial, trivial, trivial⟩

theorem a27713 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0692.g27713 ⟨trivial, trivial, trivial, trivial, trivial, a27712, trivial⟩

theorem a27714 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0692.g27714 ⟨a27713, a27711, trivial⟩

theorem a27715 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27715 ⟨trivial, a27714, trivial⟩

theorem a27716 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0692.g27716 ⟨trivial, trivial, trivial, trivial⟩

theorem a27717 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0692.g27717 ⟨trivial, a27716, trivial⟩

theorem a27718 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0692.g27718 ⟨trivial, a27717, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27719 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0692.g27719 ⟨a27718, a27715, trivial, trivial⟩

theorem a27720 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27720 ⟨trivial, trivial, trivial, trivial⟩

theorem a27721 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0693.g27721 ⟨trivial, trivial, a27720, trivial⟩

theorem a27722 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27722 ⟨trivial, trivial, trivial, trivial⟩

theorem a27723 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27723 ⟨trivial, a27722, trivial⟩

theorem a27724 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0693.g27724 ⟨trivial, a27723, a27721, trivial⟩

theorem a27725 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0693.g27725 ⟨trivial, trivial, trivial⟩

theorem a27726 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27726 ⟨trivial, a27725, trivial⟩

theorem a27727 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0693.g27727 ⟨trivial, a27726, trivial, trivial, trivial⟩

theorem a27728 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0693.g27728 ⟨trivial, trivial, a27727, trivial⟩

theorem a27729 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27729 ⟨trivial, trivial, trivial, trivial⟩

theorem a27730 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0693.g27730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27731 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0693.g27731 ⟨a27730, trivial, trivial, trivial, trivial⟩

theorem a27732 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27732 ⟨trivial, a27731, trivial⟩

theorem a27733 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0693.g27733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27734 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0693.g27734 ⟨a27733, a27732, trivial⟩

theorem a27735 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0693.g27735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27736 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27736 ⟨trivial, a27735, trivial⟩

theorem a27737 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27737 ⟨trivial, a27736, trivial⟩

theorem a27738 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27738 ⟨trivial, trivial, trivial, trivial⟩

theorem a27739 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27739 ⟨trivial, a27738, trivial⟩

theorem a27740 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0693.g27740 ⟨trivial, a27739, trivial, trivial, trivial, a27737, trivial⟩

theorem a27741 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0693.g27741 ⟨a27740, a27734, trivial⟩

theorem a27742 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27742 ⟨trivial, a27741, trivial⟩

theorem a27743 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0693.g27743 ⟨trivial, trivial, trivial⟩

theorem a27744 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27744 ⟨trivial, trivial, trivial, trivial⟩

theorem a27745 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27745 ⟨trivial, a27744, trivial⟩

theorem a27746 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0693.g27746 ⟨trivial, a27745, trivial, trivial, trivial, trivial, trivial, a27743, trivial⟩

theorem a27747 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0693.g27747 ⟨a27746, a27742, a27729, trivial, trivial⟩

theorem a27748 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27748 ⟨trivial, a27747, trivial⟩

theorem a27749 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27749 ⟨trivial, trivial, trivial, trivial⟩

theorem a27750 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27750 ⟨trivial, a27749, trivial⟩

theorem a27751 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0693.g27751 ⟨trivial, a27750, trivial, trivial, trivial⟩

theorem a27752 : GoodAt (mkPar 11 4) tab11 [3, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27752 ⟨trivial, trivial, trivial, trivial⟩

theorem a27753 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0693.g27753 ⟨trivial, trivial, trivial, trivial⟩

theorem a27754 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0693.g27754 ⟨trivial, trivial, a27753, trivial⟩

theorem a27755 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27755 ⟨trivial, a27754, trivial⟩

theorem a27756 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0693.g27756 ⟨trivial, a27755, trivial, trivial, trivial, trivial⟩

theorem a27757 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0693.g27757 ⟨trivial, a27756, trivial⟩

theorem a27758 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0693.g27758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27759 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0693.g27759 ⟨a27758, a27757, trivial, a27752, trivial, trivial, a27751, trivial⟩

theorem a27760 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0694.g27760 ⟨a27759, a27748, a27728, a27724, trivial, trivial, a27719, trivial⟩

theorem a27761 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0694.g27761 ⟨a27760, a27707, a27662, trivial, a27661, trivial⟩

theorem a27762 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0694.g27762 ⟨a27761, a27618, a27501, trivial⟩

theorem a27763 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0694.g27763 ⟨trivial, trivial, trivial⟩

theorem a27764 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0694.g27764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27765 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0694.g27765 ⟨a27764, a27763, trivial⟩

theorem a27766 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27766 ⟨trivial, a27765, trivial⟩

theorem a27767 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0694.g27767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27768 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0694.g27768 ⟨a27767, a27766, trivial, trivial, trivial, trivial⟩

theorem a27769 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0694.g27769 ⟨a27768, trivial, trivial⟩

theorem a27770 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0694.g27770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27771 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0694.g27771 ⟨a27770, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27772 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0694.g27772 ⟨a27771, trivial, trivial⟩

theorem a27773 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27773 ⟨trivial, a27772, trivial⟩

theorem a27774 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0694.g27774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27775 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0694.g27775 ⟨a27774, trivial, trivial⟩

theorem a27776 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0694.g27776 ⟨trivial, trivial, trivial, trivial⟩

theorem a27777 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27777 ⟨trivial, a27776, trivial⟩

theorem a27778 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0694.g27778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27779 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0694.g27779 ⟨a27778, a27777, trivial, trivial, a27775, trivial⟩

theorem a27780 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0694.g27780 ⟨a27779, a27773, a27769, trivial⟩

theorem a27781 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27781 ⟨trivial, a27780, trivial⟩

theorem a27782 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0694.g27782 ⟨a27781, a27762, trivial⟩

theorem a27783 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0694.g27783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27784 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0694.g27784 ⟨trivial, trivial, trivial, a27783, trivial⟩

theorem a27785 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0694.g27785 ⟨trivial, trivial, trivial, trivial⟩

theorem a27786 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0694.g27786 ⟨trivial, trivial, trivial, a27785, trivial, trivial⟩

theorem a27787 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0694.g27787 ⟨trivial, trivial, trivial, trivial⟩

theorem a27788 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27788 ⟨trivial, a27787, trivial⟩

theorem a27789 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0694.g27789 ⟨trivial, trivial, a27788, trivial⟩

theorem a27790 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0694.g27790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27791 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0694.g27791 ⟨a27790, trivial, trivial, trivial, trivial, trivial⟩

theorem a27792 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27792 ⟨trivial, a27791, trivial⟩

theorem a27793 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0694.g27793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27794 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0694.g27794 ⟨a27793, a27792, trivial, trivial, trivial, trivial⟩

theorem a27795 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0694.g27795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27796 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0694.g27796 ⟨a27795, a27794, trivial⟩

theorem a27797 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0694.g27797 ⟨trivial, trivial, trivial, trivial⟩

theorem a27798 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0694.g27798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27799 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0694.g27799 ⟨trivial, a27798, trivial⟩

theorem a27800 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27800 ⟨trivial, a27799, trivial⟩

theorem a27801 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27801 ⟨trivial, a27800, trivial⟩

theorem a27802 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0695.g27802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27803 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0695.g27803 ⟨a27802, a27801, a27797, trivial⟩

theorem a27804 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0695.g27804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27805 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0695.g27805 ⟨trivial, trivial, a27804, trivial⟩

theorem a27806 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27806 ⟨trivial, a27805, trivial⟩

theorem a27807 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0695.g27807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27808 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0695.g27808 ⟨a27807, a27806, trivial, trivial, trivial, trivial⟩

theorem a27809 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0695.g27809 ⟨a27808, a27803, a27796, trivial⟩

theorem a27810 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0695.g27810 ⟨trivial, trivial, trivial, trivial⟩

theorem a27811 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0695.g27811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27812 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27812 ⟨trivial, a27811, trivial⟩

theorem a27813 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0695.g27813 ⟨trivial, a27812, trivial, trivial, a27810, trivial⟩

theorem a27814 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0695.g27814 ⟨a27813, a27809, trivial⟩

theorem a27815 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27815 ⟨trivial, a27814, trivial⟩

theorem a27816 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0695.g27816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27817 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27817 ⟨trivial, a27816, trivial⟩

theorem a27818 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0695.g27818 ⟨trivial, a27817, trivial, trivial, trivial, trivial, trivial⟩

theorem a27819 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27819 ⟨trivial, a27818, trivial⟩

theorem a27820 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0695.g27820 ⟨trivial, trivial, a27819, trivial⟩

theorem a27821 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0695.g27821 ⟨trivial, trivial, a27820, trivial⟩

theorem a27822 : GoodAt (mkPar 11 4) tab11 [2, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0695.g27822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27823 : GoodAt (mkPar 11 4) tab11 [3, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0695.g27823 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27824 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0695.g27824 ⟨trivial, trivial, trivial, trivial⟩

theorem a27825 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0695.g27825 ⟨trivial, trivial, a27824, trivial⟩

theorem a27826 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0695.g27826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27827 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0695.g27827 ⟨trivial, trivial, a27826, trivial⟩

theorem a27828 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0695.g27828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27829 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0695.g27829 ⟨trivial, a27828, a27827, trivial⟩

theorem a27830 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0695.g27830 ⟨trivial, trivial, trivial, trivial⟩

theorem a27831 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27831 ⟨trivial, a27830, trivial⟩

theorem a27832 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0695.g27832 ⟨trivial, a27831, a27829, trivial⟩

theorem a27833 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0695.g27833 ⟨trivial, a27832, trivial⟩

theorem a27834 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0695.g27834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27835 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 18 Block0695.g27835 ⟨a27834, a27833, a27825, trivial, a27823, a27822, trivial, a27821, trivial⟩

theorem a27836 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0695.g27836 ⟨a27835, a27815, a27789, a27786, a27784, trivial, trivial⟩

theorem a27837 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0695.g27837 ⟨a27836, trivial, trivial⟩

theorem a27838 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0695.g27838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27839 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0695.g27839 ⟨a27838, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
