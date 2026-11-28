module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0768
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0769
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0770
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0771
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0190
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0191

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a30720 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0768.g30720 ⟨trivial, a30719, a30717, trivial, trivial⟩

theorem a30721 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0768.g30721 ⟨trivial, trivial, trivial⟩

theorem a30722 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0768.g30722 ⟨trivial, trivial, trivial⟩

theorem a30723 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30723 ⟨trivial, a30722, trivial⟩

theorem a30724 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30724 ⟨trivial, a30723, trivial⟩

theorem a30725 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0768.g30725 ⟨trivial, a30724, trivial, a30721, trivial⟩

theorem a30726 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30726 ⟨trivial, a30725, trivial⟩

theorem a30727 : GoodAt (mkPar 11 4) tab11 [8, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0768.g30727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30728 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 94 Block0768.g30728 ⟨a30727, a30726, trivial, a30720, trivial, trivial, trivial, trivial, a30716, trivial⟩

theorem a30729 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0768.g30729 ⟨a30728, a30712, a30689, a30684, a30678, trivial, a30677, trivial⟩

theorem a30730 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0768.g30730 ⟨a30729, a30661, a30546, a30535, trivial⟩

theorem a30731 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0768.g30731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30732 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0768.g30732 ⟨a30731, trivial, trivial⟩

theorem a30733 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0768.g30733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30734 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0768.g30734 ⟨a30733, trivial, trivial⟩

theorem a30735 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0768.g30735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30736 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0768.g30736 ⟨a30735, a30734, trivial⟩

theorem a30737 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30737 ⟨trivial, a30736, trivial⟩

theorem a30738 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0768.g30738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30739 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0768.g30739 ⟨a30738, a30737, trivial, a30732, trivial⟩

theorem a30740 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30740 ⟨trivial, a30739, trivial⟩

theorem a30741 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0768.g30741 ⟨a30740, a30730, trivial⟩

theorem a30742 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0768.g30742 ⟨trivial, trivial, trivial, trivial⟩

theorem a30743 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0768.g30743 ⟨trivial, a30742, trivial, trivial⟩

theorem a30744 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0768.g30744 ⟨a30743, trivial⟩

theorem a30745 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0768.g30745 ⟨trivial, trivial, trivial, trivial⟩

theorem a30746 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30746 ⟨trivial, a30745, trivial⟩

theorem a30747 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0768.g30747 ⟨trivial, a30746, trivial⟩

theorem a30748 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0768.g30748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30749 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0768.g30749 ⟨a30748, a30747, trivial, trivial, trivial, trivial, trivial⟩

theorem a30750 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0768.g30750 ⟨a30749, a30744, trivial⟩

theorem a30751 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0768.g30751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30752 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0768.g30752 ⟨trivial, trivial, trivial⟩

theorem a30753 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0768.g30753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30754 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0768.g30754 ⟨a30753, a30752, trivial⟩

theorem a30755 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0768.g30755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30756 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0768.g30756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30757 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0768.g30757 ⟨a30756, a30755, trivial, trivial, trivial⟩

theorem a30758 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0768.g30758 ⟨a30757, a30754, trivial⟩

theorem a30759 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0768.g30759 ⟨trivial, trivial, trivial, trivial⟩

theorem a30760 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30760 ⟨trivial, a30759, trivial⟩

theorem a30761 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0769.g30761 ⟨trivial, trivial, trivial, trivial⟩

theorem a30762 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30762 ⟨trivial, a30761, trivial⟩

theorem a30763 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30763 ⟨trivial, a30762, trivial⟩

theorem a30764 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0769.g30764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30765 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0769.g30765 ⟨a30764, a30763, trivial, trivial, trivial, trivial, a30760, trivial⟩

theorem a30766 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0769.g30766 ⟨a30765, a30758, trivial⟩

theorem a30767 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30767 ⟨trivial, a30766, trivial⟩

theorem a30768 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0769.g30768 ⟨trivial, trivial, trivial⟩

theorem a30769 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30769 ⟨trivial, a30768, trivial⟩

theorem a30770 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0769.g30770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30771 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0769.g30771 ⟨trivial, trivial, trivial⟩

theorem a30772 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0769.g30772 ⟨trivial, trivial, trivial, trivial⟩

theorem a30773 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30773 ⟨trivial, a30772, trivial⟩

theorem a30774 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30774 ⟨trivial, a30773, trivial⟩

theorem a30775 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0769.g30775 ⟨trivial, a30774, a30771, trivial⟩

theorem a30776 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30776 ⟨trivial, a30775, trivial⟩

theorem a30777 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 10 1023 Block0769.g30777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30778 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0769.g30778 ⟨a30777, a30776, trivial, a30770, trivial, trivial, trivial, a30769, trivial⟩

theorem a30779 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0769.g30779 ⟨a30778, a30767, a30751, a30750, trivial⟩

theorem a30780 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0769.g30780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30781 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0769.g30781 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30782 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0769.g30782 ⟨trivial, trivial, trivial, a30781, trivial⟩

theorem a30783 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0769.g30783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30784 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0769.g30784 ⟨trivial, trivial, trivial⟩

theorem a30785 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30785 ⟨trivial, a30784, trivial⟩

theorem a30786 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0769.g30786 ⟨trivial, a30785, trivial, trivial, trivial⟩

theorem a30787 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0769.g30787 ⟨trivial, trivial, a30786, trivial⟩

theorem a30788 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0769.g30788 ⟨trivial, trivial, trivial⟩

theorem a30789 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30789 ⟨trivial, a30788, trivial⟩

theorem a30790 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0769.g30790 ⟨trivial, a30789, trivial, trivial, trivial⟩

theorem a30791 : GoodAt (mkPar 11 4) tab11 [2, 5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30791 ⟨trivial, a30790, trivial⟩

theorem a30792 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0769.g30792 ⟨trivial, a30791, a30787, a30783, trivial⟩

theorem a30793 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0769.g30793 ⟨trivial, trivial, trivial, trivial⟩

theorem a30794 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0769.g30794 ⟨trivial, a30793, trivial⟩

theorem a30795 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0769.g30795 ⟨trivial, a30794, trivial, trivial, trivial⟩

theorem a30796 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0769.g30796 ⟨a30795, trivial, trivial⟩

theorem a30797 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0769.g30797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30798 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0769.g30798 ⟨a30797, trivial, trivial⟩

theorem a30799 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0769.g30799 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30800 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0770.g30800 ⟨a30799, a30798, trivial⟩

theorem a30801 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0770.g30801 ⟨trivial, a30800, trivial⟩

theorem a30802 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0770.g30802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30803 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0770.g30803 ⟨a30802, a30801, trivial, a30796, trivial⟩

theorem a30804 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0770.g30804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30805 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0770.g30805 ⟨trivial, a30804, trivial⟩

theorem a30806 : GoodAt (mkPar 11 4) tab11 [1, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0770.g30806 ⟨a30805, trivial⟩

theorem a30807 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0770.g30807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30808 : GoodAt (mkPar 11 4) tab11 [1, 2, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0770.g30808 ⟨trivial, a30807, trivial⟩

theorem a30809 : GoodAt (mkPar 11 4) tab11 [2, 6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0770.g30809 ⟨trivial, a30808, trivial, trivial⟩

theorem a30810 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0770.g30810 ⟨a30809, a30806, a30803, trivial⟩

theorem a30811 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0770.g30811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30812 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0770.g30812 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30813 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0770.g30813 ⟨trivial, trivial, a30812, trivial⟩

theorem a30814 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0770.g30814 ⟨trivial, a30813, trivial⟩

theorem a30815 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0770.g30815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30816 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0770.g30816 ⟨a30815, a30814, trivial, a30811, trivial, trivial⟩

theorem a30817 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0770.g30817 ⟨a30816, trivial⟩

theorem a30818 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0770.g30818 ⟨trivial, trivial, trivial, trivial⟩

theorem a30819 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0770.g30819 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30820 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0770.g30820 ⟨trivial, trivial, a30819, trivial⟩

theorem a30821 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0770.g30821 ⟨trivial, a30820, trivial⟩

theorem a30822 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0770.g30822 ⟨trivial, a30821, a30818, trivial⟩

theorem a30823 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0770.g30823 ⟨trivial, a30822, trivial⟩

theorem a30824 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0770.g30824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30825 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0770.g30825 ⟨a30824, a30823, trivial, trivial, trivial, trivial, trivial⟩

theorem a30826 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0770.g30826 ⟨a30825, trivial, a30817, trivial⟩

theorem a30827 : GoodAt (mkPar 11 4) tab11 [1, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0770.g30827 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30828 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0770.g30828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30829 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0770.g30829 ⟨a30828, trivial, trivial⟩

theorem a30830 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0770.g30830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30831 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0770.g30831 ⟨a30830, a30829, trivial⟩

theorem a30832 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0770.g30832 ⟨trivial, trivial, a30831, trivial⟩

theorem a30833 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0770.g30833 ⟨trivial, trivial, trivial, trivial⟩

theorem a30834 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0770.g30834 ⟨trivial, trivial, trivial⟩

theorem a30835 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0770.g30835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30836 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0770.g30836 ⟨a30835, a30834, trivial, trivial, trivial, trivial⟩

theorem a30837 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0770.g30837 ⟨a30836, a30833, trivial⟩

theorem a30838 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0770.g30838 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30839 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0770.g30839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30840 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30840 ⟨trivial, a30839, trivial⟩

theorem a30841 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0771.g30841 ⟨trivial, a30840, trivial, trivial⟩

theorem a30842 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0771.g30842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30843 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0771.g30843 ⟨trivial, trivial, a30842, trivial⟩

theorem a30844 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30844 ⟨trivial, a30843, trivial⟩

theorem a30845 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0771.g30845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30846 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0771.g30846 ⟨a30845, a30844, a30841, a30838, trivial, trivial, trivial⟩

theorem a30847 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0771.g30847 ⟨a30846, a30837, trivial⟩

theorem a30848 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30848 ⟨trivial, trivial, trivial, trivial⟩

theorem a30849 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30849 ⟨trivial, a30848, trivial⟩

theorem a30850 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0771.g30850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30851 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0771.g30851 ⟨a30850, trivial, trivial, trivial⟩

theorem a30852 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0771.g30852 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30853 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0771.g30853 ⟨a30852, a30851, trivial⟩

theorem a30854 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30854 ⟨trivial, a30853, trivial⟩

theorem a30855 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0771.g30855 ⟨trivial, a30854, a30849, trivial⟩

theorem a30856 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30856 ⟨trivial, trivial, trivial, trivial⟩

theorem a30857 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30857 ⟨trivial, a30856, trivial⟩

theorem a30858 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30858 ⟨trivial, trivial, trivial, trivial⟩

theorem a30859 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30859 ⟨trivial, a30858, trivial⟩

theorem a30860 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0771.g30860 ⟨trivial, a30859, trivial, trivial⟩

theorem a30861 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30861 ⟨trivial, trivial, trivial, trivial⟩

theorem a30862 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30862 ⟨trivial, trivial, trivial, trivial⟩

theorem a30863 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30863 ⟨trivial, a30862, trivial⟩

theorem a30864 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0771.g30864 ⟨trivial, a30863, a30861, trivial⟩

theorem a30865 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30865 ⟨trivial, a30864, trivial⟩

theorem a30866 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0771.g30866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30867 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0771.g30867 ⟨a30866, a30865, a30860, trivial, trivial, trivial, a30857, trivial⟩

theorem a30868 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0771.g30868 ⟨a30867, a30855, a30847, trivial⟩

theorem a30869 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30869 ⟨trivial, trivial, trivial, trivial⟩

theorem a30870 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30870 ⟨trivial, a30869, trivial⟩

theorem a30871 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0771.g30871 ⟨a30870, a30868, trivial⟩

theorem a30872 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0771.g30872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30873 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0771.g30873 ⟨a30872, trivial, trivial⟩

theorem a30874 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0771.g30874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30875 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0771.g30875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30876 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0771.g30876 ⟨a30875, a30874, a30873, trivial⟩

theorem a30877 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0771.g30877 ⟨trivial, trivial, trivial⟩

theorem a30878 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0771.g30878 ⟨trivial, trivial, trivial, trivial⟩

theorem a30879 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 7, 5, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0771.g30879 ⟨trivial, a30878, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
