module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1368
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1369
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1370
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1371
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0341

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a54720 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1368.g54720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54721 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1368.g54721 ⟨a54720, a54719, trivial, trivial⟩

theorem a54722 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1368.g54722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54723 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1368.g54723 ⟨a54722, a54721, trivial⟩

theorem a54724 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1368.g54724 ⟨a54723, trivial⟩

theorem a54725 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1368.g54725 ⟨a54724, a54714, trivial, trivial⟩

theorem a54726 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1368.g54726 ⟨trivial, trivial, trivial, trivial⟩

theorem a54727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54727 ⟨trivial, a54726, trivial⟩

theorem a54728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54728 ⟨trivial, a54727, trivial⟩

theorem a54729 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1368.g54729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1368.g54730 ⟨a54729, a54728, trivial, trivial⟩

theorem a54731 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54731 ⟨trivial, a54730, trivial⟩

theorem a54732 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1368.g54732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54733 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54733 ⟨trivial, a54732, trivial⟩

theorem a54734 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1368.g54734 ⟨trivial, a54733, trivial, trivial, trivial, trivial, trivial⟩

theorem a54735 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1368.g54735 ⟨a54734, a54731, trivial, trivial⟩

theorem a54736 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1368.g54736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54737 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1368.g54737 ⟨a54736, a54735, trivial⟩

theorem a54738 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1368.g54738 ⟨a54737, trivial⟩

theorem a54739 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1368.g54739 ⟨trivial, trivial, trivial⟩

theorem a54740 : GoodAt (mkPar 12 5) tab12 [3, 1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1368.g54740 ⟨a54739, trivial⟩

theorem a54741 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1368.g54741 ⟨a54740, a54738, trivial, trivial, trivial⟩

theorem a54742 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1368.g54742 ⟨a54741, a54725, trivial⟩

theorem a54743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1368.g54743 ⟨trivial, trivial, trivial, trivial⟩

theorem a54744 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1368.g54744 ⟨a54743, trivial⟩

theorem a54745 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1368.g54745 ⟨a54744, trivial, trivial⟩

theorem a54746 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1368.g54746 ⟨trivial, trivial, trivial, trivial⟩

theorem a54747 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1368.g54747 ⟨trivial, trivial, trivial⟩

theorem a54748 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1368.g54748 ⟨a54747, trivial⟩

theorem a54749 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1368.g54749 ⟨trivial, a54748, trivial, trivial, trivial⟩

theorem a54750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1368.g54750 ⟨a54749, trivial, a54746, trivial⟩

theorem a54751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1368.g54751 ⟨a54750, trivial⟩

theorem a54752 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1368.g54752 ⟨trivial, trivial, trivial, trivial⟩

theorem a54753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1368.g54753 ⟨trivial, trivial, trivial, trivial⟩

theorem a54754 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54754 ⟨trivial, a54753, trivial⟩

theorem a54755 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1368.g54755 ⟨trivial, trivial, trivial⟩

theorem a54756 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54756 ⟨trivial, a54755, trivial⟩

theorem a54757 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1368.g54757 ⟨trivial, a54756, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54758 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1368.g54758 ⟨a54757, a54754, trivial⟩

theorem a54759 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1368.g54759 ⟨trivial, a54758, trivial⟩

theorem a54760 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1369.g54760 ⟨trivial, trivial, trivial, trivial⟩

theorem a54761 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54761 ⟨trivial, a54760, trivial⟩

theorem a54762 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1369.g54762 ⟨trivial, a54761, trivial, trivial, trivial, trivial, trivial⟩

theorem a54763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1369.g54763 ⟨a54762, a54759, a54752, trivial, trivial⟩

theorem a54764 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1369.g54764 ⟨a54763, a54751, trivial⟩

theorem a54765 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1369.g54765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1369.g54766 ⟨a54765, trivial, trivial⟩

theorem a54767 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1369.g54767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1369.g54768 ⟨a54767, trivial, trivial⟩

theorem a54769 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54769 ⟨trivial, a54768, trivial⟩

theorem a54770 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1369.g54770 ⟨trivial, a54769, trivial, trivial⟩

theorem a54771 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54771 ⟨trivial, a54770, trivial⟩

theorem a54772 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1369.g54772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1369.g54773 ⟨a54772, a54771, trivial, trivial, a54766, trivial⟩

theorem a54774 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1369.g54774 ⟨a54773, a54764, trivial⟩

theorem a54775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1369.g54775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54776 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1369.g54776 ⟨a54775, trivial, trivial⟩

theorem a54777 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54777 ⟨trivial, a54776, trivial⟩

theorem a54778 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54778 ⟨trivial, a54777, trivial⟩

theorem a54779 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1369.g54779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54780 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1369.g54780 ⟨a54779, a54778, trivial, trivial, trivial⟩

theorem a54781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1369.g54781 ⟨a54780, trivial, trivial⟩

theorem a54782 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1369.g54782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54783 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1369.g54783 ⟨a54782, trivial, trivial⟩

theorem a54784 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1369.g54784 ⟨trivial, trivial, trivial⟩

theorem a54785 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54785 ⟨trivial, a54784, trivial⟩

theorem a54786 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1369.g54786 ⟨trivial, a54785, trivial, trivial⟩

theorem a54787 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54787 ⟨trivial, a54786, trivial⟩

theorem a54788 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54788 ⟨trivial, a54787, trivial⟩

theorem a54789 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1369.g54789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54790 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1369.g54790 ⟨a54789, trivial, trivial⟩

theorem a54791 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54791 ⟨trivial, a54790, trivial⟩

theorem a54792 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1369.g54792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54793 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1369.g54793 ⟨a54792, a54791, a54788, trivial, trivial, a54783, trivial⟩

theorem a54794 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1369.g54794 ⟨a54793, a54781, trivial⟩

theorem a54795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1369.g54795 ⟨trivial, trivial, trivial, trivial⟩

theorem a54796 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1369.g54796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54797 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1369.g54797 ⟨a54796, trivial, trivial, trivial, a54795, trivial⟩

theorem a54798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1369.g54798 ⟨a54797, a54794, trivial⟩

theorem a54799 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1369.g54799 ⟨trivial, a54798, trivial⟩

theorem a54800 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1370.g54800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1370.g54801 ⟨a54800, trivial, trivial⟩

theorem a54802 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1370.g54802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54803 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1370.g54803 ⟨a54802, a54801, trivial⟩

theorem a54804 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1370.g54804 ⟨trivial, trivial, trivial⟩

theorem a54805 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1370.g54805 ⟨trivial, a54804, trivial⟩

theorem a54806 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1370.g54806 ⟨trivial, a54805, a54803, trivial⟩

theorem a54807 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1370.g54807 ⟨trivial, trivial, trivial⟩

theorem a54808 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1370.g54808 ⟨trivial, trivial, a54807, trivial⟩

theorem a54809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1370.g54809 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54810 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1370.g54810 ⟨a54809, trivial, trivial⟩

theorem a54811 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1370.g54811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54812 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1370.g54812 ⟨a54811, trivial, trivial⟩

theorem a54813 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1370.g54813 ⟨trivial, a54812, trivial⟩

theorem a54814 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1370.g54814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54815 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1370.g54815 ⟨a54814, a54813, a54810, trivial⟩

theorem a54816 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1370.g54816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1370.g54817 ⟨a54816, trivial, trivial⟩

theorem a54818 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1370.g54818 ⟨trivial, a54817, trivial⟩

theorem a54819 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1370.g54819 ⟨trivial, a54818, trivial, trivial⟩

theorem a54820 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1370.g54820 ⟨trivial, a54819, trivial⟩

theorem a54821 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1370.g54821 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54822 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1370.g54822 ⟨a54821, a54820, a54815, trivial⟩

theorem a54823 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1370.g54823 ⟨trivial, a54822, trivial⟩

theorem a54824 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1370.g54824 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54825 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1370.g54825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54826 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1370.g54826 ⟨trivial, a54825, trivial⟩

theorem a54827 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1370.g54827 ⟨trivial, a54826, trivial, trivial, trivial, trivial, trivial, a54824, trivial⟩

theorem a54828 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1370.g54828 ⟨a54827, a54823, a54808, trivial, trivial, a54806, trivial⟩

theorem a54829 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1370.g54829 ⟨a54828, a54799, a54774, trivial⟩

theorem a54830 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1370.g54830 ⟨trivial, trivial, trivial, trivial⟩

theorem a54831 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1370.g54831 ⟨a54830, trivial⟩

theorem a54832 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1370.g54832 ⟨a54831, a54829, trivial⟩

theorem a54833 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1370.g54833 ⟨trivial, trivial, trivial, trivial⟩

theorem a54834 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1370.g54834 ⟨trivial, trivial, trivial, trivial⟩

theorem a54835 : GoodAt (mkPar 12 5) tab12 [2, 2, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1370.g54835 ⟨a54834, trivial⟩

theorem a54836 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1370.g54836 ⟨trivial, a54835, trivial, a54833, trivial⟩

theorem a54837 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1370.g54837 ⟨a54836, a54832, a54745, trivial⟩

theorem a54838 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1370.g54838 ⟨trivial, trivial, trivial, trivial⟩

theorem a54839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1370.g54839 ⟨trivial, trivial, trivial, a54838, trivial⟩

theorem a54840 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1371.g54840 ⟨a54839, trivial⟩

theorem a54841 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1371.g54841 ⟨a54840, trivial⟩

theorem a54842 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1371.g54842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54843 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1371.g54843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54844 : GoodAt (mkPar 12 5) tab12 [1, 1, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1371.g54844 ⟨a54843, trivial⟩

theorem a54845 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1371.g54845 ⟨trivial, a54844, a54842, trivial⟩

theorem a54846 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1371.g54846 ⟨a54845, a54841, trivial⟩

theorem a54847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1371.g54847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54848 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54848 ⟨trivial, a54847, trivial⟩

theorem a54849 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1371.g54849 ⟨trivial, a54848, trivial, trivial, trivial⟩

theorem a54850 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54850 ⟨trivial, a54849, trivial⟩

theorem a54851 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1371.g54851 ⟨a54850, trivial⟩

theorem a54852 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1371.g54852 ⟨trivial, a54851, trivial, trivial, trivial⟩

theorem a54853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1371.g54853 ⟨a54852, trivial, trivial⟩

theorem a54854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1371.g54854 ⟨a54853, trivial⟩

theorem a54855 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1371.g54855 ⟨trivial, trivial, trivial⟩

theorem a54856 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1371.g54856 ⟨trivial, trivial, trivial, trivial⟩

theorem a54857 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1371.g54857 ⟨a54856, trivial, a54855, trivial⟩

theorem a54858 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1371.g54858 ⟨trivial, trivial, trivial, trivial⟩

theorem a54859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54859 ⟨trivial, a54858, trivial⟩

theorem a54860 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1371.g54860 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54861 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54861 ⟨trivial, a54860, trivial⟩

theorem a54862 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1371.g54862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54863 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1371.g54863 ⟨a54862, a54861, trivial, trivial, trivial, trivial, trivial⟩

theorem a54864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1371.g54864 ⟨a54863, a54859, trivial, trivial⟩

theorem a54865 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1371.g54865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54866 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1371.g54866 ⟨a54865, a54864, trivial⟩

theorem a54867 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1371.g54867 ⟨trivial, trivial, trivial, trivial⟩

theorem a54868 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1371.g54868 ⟨trivial, trivial, a54867, trivial⟩

theorem a54869 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1371.g54869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54870 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54870 ⟨trivial, a54869, trivial⟩

theorem a54871 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1371.g54871 ⟨trivial, a54870, trivial, trivial, trivial⟩

theorem a54872 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54872 ⟨trivial, a54871, trivial⟩

theorem a54873 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54873 ⟨trivial, a54872, trivial⟩

theorem a54874 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1371.g54874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54875 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1371.g54875 ⟨a54874, a54873, trivial, trivial, trivial, a54868, trivial⟩

theorem a54876 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1371.g54876 ⟨a54875, a54866, trivial⟩

theorem a54877 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1371.g54877 ⟨trivial, a54876, trivial⟩

theorem a54878 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1371.g54878 ⟨trivial, trivial, trivial⟩

theorem a54879 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 1, 0, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1371.g54879 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
