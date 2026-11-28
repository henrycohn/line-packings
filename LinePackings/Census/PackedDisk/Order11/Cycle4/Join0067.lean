module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0268
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0269
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0270
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0271
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0066

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a10720 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0268.g10720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10721 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0268.g10721 ⟨a10720, a10719, trivial, trivial, trivial⟩

theorem a10722 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0268.g10722 ⟨trivial, a10721, trivial⟩

theorem a10723 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0268.g10723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10724 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0268.g10724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10725 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0268.g10725 ⟨trivial, a10724, trivial⟩

theorem a10726 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0268.g10726 ⟨trivial, a10725, trivial, trivial, trivial, a10723, trivial⟩

theorem a10727 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0268.g10727 ⟨a10726, a10722, trivial, trivial, trivial⟩

theorem a10728 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0268.g10728 ⟨a10727, a10717, trivial⟩

theorem a10729 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0268.g10729 ⟨trivial, trivial, trivial⟩

theorem a10730 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0268.g10730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10731 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0268.g10731 ⟨a10730, trivial, a10729, trivial⟩

theorem a10732 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0268.g10732 ⟨a10731, a10728, trivial⟩

theorem a10733 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0268.g10733 ⟨trivial, trivial, trivial, trivial⟩

theorem a10734 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0268.g10734 ⟨trivial, trivial, trivial⟩

theorem a10735 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0268.g10735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10736 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0268.g10736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10737 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0268.g10737 ⟨a10736, trivial, trivial, trivial, a10735, trivial⟩

theorem a10738 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0268.g10738 ⟨a10737, a10734, trivial, a10733, trivial⟩

theorem a10739 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0268.g10739 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10740 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0268.g10740 ⟨trivial, a10739, trivial⟩

theorem a10741 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0268.g10741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10742 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0268.g10742 ⟨trivial, trivial, trivial, trivial, trivial, a10741, trivial⟩

theorem a10743 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0268.g10743 ⟨a10742, a10740, trivial, trivial, trivial⟩

theorem a10744 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0268.g10744 ⟨a10743, a10738, trivial⟩

theorem a10745 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0268.g10745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10746 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0268.g10746 ⟨a10745, trivial, trivial, trivial⟩

theorem a10747 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0268.g10747 ⟨trivial, trivial, trivial, trivial⟩

theorem a10748 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0268.g10748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10749 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0268.g10749 ⟨trivial, a10748, trivial⟩

theorem a10750 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0268.g10750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10751 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0268.g10751 ⟨a10750, a10749, trivial, trivial, a10747, trivial⟩

theorem a10752 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0268.g10752 ⟨a10751, a10746, trivial⟩

theorem a10753 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0268.g10753 ⟨trivial, a10752, trivial⟩

theorem a10754 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0268.g10754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10755 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0268.g10755 ⟨a10754, trivial, trivial, trivial, trivial⟩

theorem a10756 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0268.g10756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10757 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0268.g10757 ⟨a10756, a10755, trivial⟩

theorem a10758 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0268.g10758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10759 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0268.g10759 ⟨trivial, a10758, trivial⟩

theorem a10760 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0269.g10760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10761 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0269.g10761 ⟨a10760, a10759, trivial, trivial⟩

theorem a10762 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0269.g10762 ⟨trivial, a10761, trivial⟩

theorem a10763 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0269.g10763 ⟨trivial, trivial, trivial, trivial⟩

theorem a10764 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0269.g10764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10765 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0269.g10765 ⟨trivial, a10764, trivial⟩

theorem a10766 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0269.g10766 ⟨trivial, a10765, trivial, trivial, trivial, trivial, a10763, trivial⟩

theorem a10767 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0269.g10767 ⟨a10766, a10762, trivial, trivial, a10757, trivial⟩

theorem a10768 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0269.g10768 ⟨a10767, a10753, a10744, trivial⟩

theorem a10769 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0269.g10769 ⟨trivial, trivial, trivial, trivial⟩

theorem a10770 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0269.g10770 ⟨a10769, trivial⟩

theorem a10771 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0269.g10771 ⟨a10770, a10768, trivial⟩

theorem a10772 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0269.g10772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10773 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0269.g10773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10774 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0269.g10774 ⟨trivial, a10773, trivial⟩

theorem a10775 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0269.g10775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10776 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0269.g10776 ⟨a10775, a10774, trivial, a10772, trivial⟩

theorem a10777 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0269.g10777 ⟨trivial, trivial, trivial⟩

theorem a10778 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0269.g10778 ⟨trivial, a10777, trivial, trivial, trivial, trivial⟩

theorem a10779 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0269.g10779 ⟨a10778, trivial, a10776, trivial⟩

theorem a10780 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0269.g10780 ⟨trivial, trivial, trivial⟩

theorem a10781 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0269.g10781 ⟨trivial, a10780, trivial⟩

theorem a10782 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0269.g10782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10783 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0269.g10783 ⟨a10782, a10781, a10779, trivial⟩

theorem a10784 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0269.g10784 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10785 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0269.g10785 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10786 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0269.g10786 ⟨a10785, trivial, a10784, trivial⟩

theorem a10787 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0269.g10787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10788 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0269.g10788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10789 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0269.g10789 ⟨a10788, trivial, a10787, trivial⟩

theorem a10790 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0269.g10790 ⟨trivial, a10789, trivial⟩

theorem a10791 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0269.g10791 ⟨trivial, trivial, trivial, trivial⟩

theorem a10792 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0269.g10792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10793 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0269.g10793 ⟨trivial, a10792, trivial⟩

theorem a10794 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0269.g10794 ⟨trivial, a10793, trivial, trivial, trivial, a10791, trivial⟩

theorem a10795 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0269.g10795 ⟨a10794, a10790, trivial, a10786, trivial⟩

theorem a10796 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0269.g10796 ⟨a10795, trivial⟩

theorem a10797 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0269.g10797 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10798 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0269.g10798 ⟨trivial, trivial, trivial, a10797, trivial⟩

theorem a10799 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0269.g10799 ⟨trivial, trivial, trivial, a10798, trivial⟩

theorem a10800 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0270.g10800 ⟨a10799, trivial⟩

theorem a10801 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0270.g10801 ⟨a10800, a10796, trivial, a10783, trivial⟩

theorem a10802 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0270.g10802 ⟨a10801, a10771, trivial, a10732, trivial⟩

theorem a10803 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0270.g10803 ⟨a10802, a10705, a10638, trivial⟩

theorem a10804 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0270.g10804 ⟨a10803, trivial⟩

theorem a10805 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0270.g10805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10806 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0270.g10806 ⟨a10805, trivial, trivial⟩

theorem a10807 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0270.g10807 ⟨trivial, trivial, trivial, trivial⟩

theorem a10808 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0270.g10808 ⟨trivial, trivial, trivial, a10807, trivial⟩

theorem a10809 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0270.g10809 ⟨a10808, trivial, a10806, trivial⟩

theorem a10810 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0270.g10810 ⟨a10809, trivial, trivial⟩

theorem a10811 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0270.g10811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10812 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0270.g10812 ⟨a10811, trivial, trivial⟩

theorem a10813 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0270.g10813 ⟨trivial, a10812, trivial⟩

theorem a10814 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0270.g10814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10815 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0270.g10815 ⟨trivial, trivial, trivial, trivial⟩

theorem a10816 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0270.g10816 ⟨trivial, a10815, trivial⟩

theorem a10817 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0270.g10817 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10818 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0270.g10818 ⟨a10817, a10816, trivial, trivial, a10814, trivial⟩

theorem a10819 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0270.g10819 ⟨a10818, a10813, trivial, trivial⟩

theorem a10820 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0270.g10820 ⟨a10819, a10810, trivial⟩

theorem a10821 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0270.g10821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10822 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0270.g10822 ⟨a10821, trivial, trivial⟩

theorem a10823 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0270.g10823 ⟨trivial, trivial, trivial⟩

theorem a10824 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0270.g10824 ⟨trivial, trivial, trivial, trivial⟩

theorem a10825 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0270.g10825 ⟨trivial, a10824, trivial⟩

theorem a10826 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0270.g10826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10827 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0270.g10827 ⟨a10826, a10825, trivial, trivial, a10823, trivial⟩

theorem a10828 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0270.g10828 ⟨a10827, a10822, trivial⟩

theorem a10829 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0270.g10829 ⟨trivial, trivial, trivial, trivial⟩

theorem a10830 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0270.g10830 ⟨trivial, trivial, trivial, trivial⟩

theorem a10831 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0270.g10831 ⟨trivial, a10830, trivial⟩

theorem a10832 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0270.g10832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10833 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0270.g10833 ⟨a10832, a10831, a10829, trivial⟩

theorem a10834 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0270.g10834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10835 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0270.g10835 ⟨trivial, a10834, trivial⟩

theorem a10836 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0270.g10836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10837 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0270.g10837 ⟨trivial, trivial, trivial, trivial, trivial, a10836, trivial⟩

theorem a10838 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0270.g10838 ⟨a10837, a10835, trivial, trivial, trivial, a10833, trivial⟩

theorem a10839 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0270.g10839 ⟨a10838, trivial, a10828, trivial⟩

theorem a10840 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10840 ⟨a10839, a10820, trivial⟩

theorem a10841 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0271.g10841 ⟨trivial, trivial, trivial⟩

theorem a10842 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0271.g10842 ⟨trivial, a10841, trivial⟩

theorem a10843 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10843 ⟨a10842, a10840, trivial⟩

theorem a10844 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0271.g10844 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10845 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0271.g10845 ⟨a10844, trivial, trivial⟩

theorem a10846 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0271.g10846 ⟨trivial, trivial, trivial, trivial⟩

theorem a10847 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0271.g10847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10848 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0271.g10848 ⟨a10847, trivial, trivial, a10846, trivial⟩

theorem a10849 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10849 ⟨a10848, a10845, trivial⟩

theorem a10850 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0271.g10850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10851 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0271.g10851 ⟨a10850, trivial, trivial, trivial, trivial⟩

theorem a10852 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10852 ⟨a10851, a10849, trivial⟩

theorem a10853 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0271.g10853 ⟨trivial, trivial, trivial⟩

theorem a10854 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0271.g10854 ⟨trivial, a10853, trivial⟩

theorem a10855 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0271.g10855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10856 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10856 ⟨a10855, a10854, trivial⟩

theorem a10857 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0271.g10857 ⟨trivial, trivial, trivial, trivial⟩

theorem a10858 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0271.g10858 ⟨trivial, a10857, trivial⟩

theorem a10859 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0271.g10859 ⟨trivial, trivial, trivial, trivial⟩

theorem a10860 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0271.g10860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10861 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0271.g10861 ⟨trivial, a10860, trivial⟩

theorem a10862 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0271.g10862 ⟨trivial, a10861, trivial, trivial, trivial, trivial, a10859, trivial⟩

theorem a10863 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0271.g10863 ⟨a10862, a10858, trivial, trivial, a10856, trivial⟩

theorem a10864 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10864 ⟨a10863, a10852, trivial⟩

theorem a10865 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0271.g10865 ⟨trivial, trivial, trivial, trivial⟩

theorem a10866 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0271.g10866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10867 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0271.g10867 ⟨trivial, trivial, trivial, a10866, trivial⟩

theorem a10868 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10868 ⟨a10867, a10865, trivial⟩

theorem a10869 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0271.g10869 ⟨trivial, trivial, trivial, trivial⟩

theorem a10870 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0271.g10870 ⟨trivial, a10869, trivial⟩

theorem a10871 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0271.g10871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10872 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0271.g10872 ⟨a10871, a10870, trivial, trivial, trivial⟩

theorem a10873 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10873 ⟨a10872, a10868, trivial⟩

theorem a10874 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0271.g10874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10875 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0271.g10875 ⟨a10874, trivial, trivial⟩

theorem a10876 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0271.g10876 ⟨trivial, a10875, trivial⟩

theorem a10877 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0271.g10877 ⟨trivial, trivial, trivial⟩

theorem a10878 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0271.g10878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10879 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0271.g10879 ⟨a10878, a10877, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
