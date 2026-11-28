module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1968
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1969
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1970
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1971
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0490
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0491

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a78720 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78720 ⟨trivial, a78719, trivial⟩

theorem a78721 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1968.g78721 ⟨a78720, a78713, trivial⟩

theorem a78722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1968.g78722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78723 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1968.g78723 ⟨a78722, trivial, trivial⟩

theorem a78724 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1968.g78724 ⟨trivial, trivial, trivial⟩

theorem a78725 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1968.g78725 ⟨trivial, a78724, trivial, trivial, trivial⟩

theorem a78726 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1968.g78726 ⟨trivial, trivial, trivial⟩

theorem a78727 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78727 ⟨trivial, a78726, trivial⟩

theorem a78728 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block1968.g78728 ⟨trivial, a78727, trivial, a78725, trivial, trivial⟩

theorem a78729 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1968.g78729 ⟨trivial, trivial, trivial⟩

theorem a78730 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78730 ⟨trivial, a78729, trivial⟩

theorem a78731 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1968.g78731 ⟨trivial, trivial, trivial⟩

theorem a78732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78732 ⟨trivial, a78731, trivial⟩

theorem a78733 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78733 ⟨trivial, a78732, trivial⟩

theorem a78734 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1968.g78734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78735 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1968.g78735 ⟨a78734, a78733, trivial⟩

theorem a78736 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78736 ⟨trivial, a78735, trivial⟩

theorem a78737 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1968.g78737 ⟨trivial, a78736, trivial, a78730, trivial⟩

theorem a78738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1968.g78738 ⟨trivial, trivial, trivial, trivial⟩

theorem a78739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1968.g78739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1968.g78740 ⟨a78739, a78738, trivial⟩

theorem a78741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78741 ⟨trivial, a78740, trivial⟩

theorem a78742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1968.g78742 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78743 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1968.g78743 ⟨a78742, a78741, trivial⟩

theorem a78744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1968.g78744 ⟨trivial, trivial, trivial, trivial⟩

theorem a78745 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1968.g78745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a78744, trivial⟩

theorem a78746 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1968.g78746 ⟨a78745, a78743, trivial⟩

theorem a78747 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78747 ⟨trivial, a78746, trivial⟩

theorem a78748 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1968.g78748 ⟨trivial, trivial, trivial, trivial⟩

theorem a78749 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1968.g78749 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78750 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1968.g78750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78751 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1968.g78751 ⟨trivial, trivial, trivial, trivial⟩

theorem a78752 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78752 ⟨trivial, a78751, trivial⟩

theorem a78753 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1968.g78753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78754 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block1968.g78754 ⟨a78753, a78752, trivial, a78750, a78749, trivial, trivial, trivial, a78748, trivial⟩

theorem a78755 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1968.g78755 ⟨a78754, a78747, a78737, a78728, a78723, trivial⟩

theorem a78756 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1968.g78756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78757 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1968.g78757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1968.g78758 ⟨trivial, trivial, trivial⟩

theorem a78759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1968.g78759 ⟨trivial, a78758, trivial⟩

theorem a78760 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1969.g78760 ⟨trivial, a78759, trivial, trivial⟩

theorem a78761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1969.g78761 ⟨trivial, trivial, trivial, trivial⟩

theorem a78762 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78762 ⟨trivial, a78761, trivial⟩

theorem a78763 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1969.g78763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78764 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78764 ⟨trivial, a78763, trivial⟩

theorem a78765 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1969.g78765 ⟨trivial, a78764, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78766 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1969.g78766 ⟨a78765, a78762, trivial, a78760, trivial⟩

theorem a78767 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1969.g78767 ⟨trivial, trivial, a78766, trivial⟩

theorem a78768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1969.g78768 ⟨trivial, trivial, trivial, trivial⟩

theorem a78769 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1969.g78769 ⟨a78768, trivial, trivial⟩

theorem a78770 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1969.g78770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78771 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1969.g78771 ⟨trivial, trivial, a78770, trivial⟩

theorem a78772 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1969.g78772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78773 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1969.g78773 ⟨a78772, a78771, trivial⟩

theorem a78774 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1969.g78774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1969.g78775 ⟨a78774, a78773, trivial⟩

theorem a78776 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78776 ⟨trivial, a78775, trivial⟩

theorem a78777 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1969.g78777 ⟨trivial, trivial, trivial, trivial⟩

theorem a78778 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78778 ⟨trivial, a78777, trivial⟩

theorem a78779 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1969.g78779 ⟨trivial, a78778, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78780 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1969.g78780 ⟨a78779, a78776, a78769, trivial⟩

theorem a78781 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1969.g78781 ⟨trivial, trivial, trivial⟩

theorem a78782 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78782 ⟨trivial, a78781, trivial⟩

theorem a78783 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1969.g78783 ⟨trivial, a78782, trivial, trivial, trivial⟩

theorem a78784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1969.g78784 ⟨trivial, trivial, trivial⟩

theorem a78785 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1969.g78785 ⟨trivial, trivial, a78784, trivial⟩

theorem a78786 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1969.g78786 ⟨trivial, trivial, trivial⟩

theorem a78787 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1969.g78787 ⟨trivial, trivial, trivial, trivial⟩

theorem a78788 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1969.g78788 ⟨a78787, a78786, trivial⟩

theorem a78789 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1969.g78789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1969.g78790 ⟨a78789, trivial, trivial, trivial, trivial, trivial⟩

theorem a78791 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1969.g78791 ⟨a78790, a78788, trivial⟩

theorem a78792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1969.g78792 ⟨trivial, trivial, trivial, trivial⟩

theorem a78793 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78793 ⟨trivial, a78792, trivial⟩

theorem a78794 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1969.g78794 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1969.g78795 ⟨a78794, a78793, trivial⟩

theorem a78796 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1969.g78796 ⟨trivial, a78795, trivial⟩

theorem a78797 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1969.g78797 ⟨trivial, trivial, trivial, trivial⟩

theorem a78798 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1969.g78798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78799 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block1969.g78799 ⟨a78798, trivial, trivial, trivial, trivial, trivial, a78797, trivial⟩

theorem a78800 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1970.g78800 ⟨a78799, a78796, a78791, trivial⟩

theorem a78801 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78801 ⟨trivial, a78800, trivial⟩

theorem a78802 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1970.g78802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78803 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1970.g78803 ⟨trivial, trivial, trivial, trivial⟩

theorem a78804 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1970.g78804 ⟨trivial, trivial, trivial, trivial⟩

theorem a78805 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78805 ⟨trivial, a78804, trivial⟩

theorem a78806 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1970.g78806 ⟨trivial, a78805, trivial, a78803, trivial⟩

theorem a78807 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78807 ⟨trivial, a78806, trivial⟩

theorem a78808 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1970.g78808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78809 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1970.g78809 ⟨a78808, a78807, trivial, trivial, trivial, trivial, trivial, a78802, trivial⟩

theorem a78810 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1970.g78810 ⟨a78809, a78801, a78785, a78783, a78780, trivial⟩

theorem a78811 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1970.g78811 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78812 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78812 ⟨trivial, a78811, trivial⟩

theorem a78813 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1970.g78813 ⟨a78812, a78810, trivial⟩

theorem a78814 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1970.g78814 ⟨trivial, trivial, trivial, trivial⟩

theorem a78815 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1970.g78815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78816 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1970.g78816 ⟨trivial, trivial, trivial, trivial⟩

theorem a78817 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78817 ⟨trivial, a78816, trivial⟩

theorem a78818 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 42 Block1970.g78818 ⟨trivial, a78817, trivial, a78815, trivial, a78814, trivial⟩

theorem a78819 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1970.g78819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78820 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1970.g78820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78821 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1970.g78821 ⟨trivial, trivial, a78820, trivial⟩

theorem a78822 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1970.g78822 ⟨trivial, trivial, trivial⟩

theorem a78823 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78823 ⟨trivial, a78822, trivial⟩

theorem a78824 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1970.g78824 ⟨trivial, a78823, trivial, trivial, trivial⟩

theorem a78825 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1970.g78825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78826 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78826 ⟨trivial, a78825, trivial⟩

theorem a78827 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1970.g78827 ⟨trivial, a78826, trivial, trivial, trivial, a78824, trivial⟩

theorem a78828 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78828 ⟨trivial, a78827, trivial⟩

theorem a78829 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1970.g78829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78830 : GoodAt (mkPar 12 5) tab12 [9, 9, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1970.g78830 ⟨a78829, trivial⟩

theorem a78831 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 511 Block1970.g78831 ⟨a78830, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78832 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 62 Block1970.g78832 ⟨a78831, a78828, a78821, a78819, trivial, trivial, trivial, trivial, trivial, a78818, trivial⟩

theorem a78833 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block1970.g78833 ⟨a78832, a78813, a78767, a78757, a78756, trivial, trivial, a78755, trivial⟩

theorem a78834 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1970.g78834 ⟨a78833, a78721, a78517, a78501, a78491, trivial⟩

theorem a78835 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1970.g78835 ⟨trivial, trivial, trivial⟩

theorem a78836 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78836 ⟨trivial, a78835, trivial⟩

theorem a78837 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1970.g78837 ⟨trivial, a78836, trivial⟩

theorem a78838 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1970.g78838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78839 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1970.g78839 ⟨a78838, a78837, trivial⟩

theorem a78840 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78840 ⟨trivial, a78839, trivial⟩

theorem a78841 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1971.g78841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78842 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1971.g78842 ⟨a78841, a78840, trivial, trivial, trivial⟩

theorem a78843 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1971.g78843 ⟨trivial, trivial, trivial, trivial⟩

theorem a78844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1971.g78844 ⟨trivial, trivial, trivial⟩

theorem a78845 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78845 ⟨trivial, a78844, trivial⟩

theorem a78846 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1971.g78846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78847 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1971.g78847 ⟨a78846, a78845, a78843, trivial, trivial⟩

theorem a78848 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78848 ⟨trivial, a78847, trivial⟩

theorem a78849 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1971.g78849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78850 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1971.g78850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78851 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78851 ⟨trivial, a78850, trivial⟩

theorem a78852 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1971.g78852 ⟨trivial, a78851, trivial, trivial, trivial, trivial, trivial, a78849, trivial⟩

theorem a78853 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1971.g78853 ⟨a78852, a78848, trivial, trivial, a78842, trivial⟩

theorem a78854 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78854 ⟨trivial, a78853, trivial⟩

theorem a78855 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1971.g78855 ⟨a78854, a78834, trivial⟩

theorem a78856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1971.g78856 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1971.g78857 ⟨a78856, trivial, trivial⟩

theorem a78858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1971.g78858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1971.g78859 ⟨a78858, trivial, trivial⟩

theorem a78860 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78860 ⟨trivial, a78859, trivial⟩

theorem a78861 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78861 ⟨trivial, a78860, trivial⟩

theorem a78862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78862 ⟨trivial, a78861, trivial⟩

theorem a78863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1971.g78863 ⟨trivial, trivial, a78862, trivial⟩

theorem a78864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1971.g78864 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78865 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1971.g78865 ⟨trivial, trivial, trivial, a78864, trivial⟩

theorem a78866 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1971.g78866 ⟨trivial, trivial, trivial, trivial⟩

theorem a78867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1971.g78867 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78868 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1971.g78868 ⟨trivial, trivial, trivial, a78867, trivial⟩

theorem a78869 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1971.g78869 ⟨a78868, trivial⟩

theorem a78870 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1971.g78870 ⟨trivial, a78869, trivial⟩

theorem a78871 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1971.g78871 ⟨trivial, a78870, a78866, trivial, trivial, trivial⟩

theorem a78872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1971.g78872 ⟨a78871, a78865, trivial⟩

theorem a78873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1971.g78873 ⟨trivial, trivial, trivial, trivial⟩

theorem a78874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1971.g78874 ⟨a78873, a78872, trivial⟩

theorem a78875 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1971.g78875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78876 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1971.g78876 ⟨a78875, a78874, trivial⟩

theorem a78877 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1971.g78877 ⟨trivial, trivial, trivial⟩

theorem a78878 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1971.g78878 ⟨trivial, trivial, a78877, trivial⟩

theorem a78879 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1971.g78879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
