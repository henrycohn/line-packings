module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1668
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1669
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1670
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1671
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0416

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a66720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1668.g66720 ⟨a66719, a66698, a66684, trivial, trivial⟩

theorem a66721 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1668.g66721 ⟨trivial, trivial, trivial⟩

theorem a66722 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1668.g66722 ⟨trivial, trivial, trivial, trivial⟩

theorem a66723 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1668.g66723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66724 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1668.g66724 ⟨a66723, trivial, trivial, trivial, a66722, trivial⟩

theorem a66725 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1668.g66725 ⟨a66724, trivial, a66721, trivial⟩

theorem a66726 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66726 ⟨trivial, a66725, trivial⟩

theorem a66727 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1668.g66727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66728 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1668.g66728 ⟨a66727, trivial, trivial, trivial, trivial⟩

theorem a66729 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1668.g66729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66730 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1668.g66730 ⟨a66729, trivial, trivial, trivial, trivial⟩

theorem a66731 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66731 ⟨trivial, a66730, trivial⟩

theorem a66732 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1668.g66732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66733 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1668.g66733 ⟨trivial, trivial, trivial⟩

theorem a66734 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1668.g66734 ⟨trivial, a66733, trivial, trivial, trivial, a66732, trivial⟩

theorem a66735 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1668.g66735 ⟨a66734, a66731, trivial, trivial, trivial, a66728, trivial⟩

theorem a66736 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1668.g66736 ⟨a66735, a66726, trivial, trivial, trivial⟩

theorem a66737 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1668.g66737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66738 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66738 ⟨trivial, a66737, trivial⟩

theorem a66739 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1668.g66739 ⟨a66738, a66736, trivial⟩

theorem a66740 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1668.g66740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66741 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1668.g66741 ⟨trivial, trivial, trivial, trivial⟩

theorem a66742 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1668.g66742 ⟨trivial, trivial, trivial, trivial⟩

theorem a66743 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1668.g66743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66744 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1668.g66744 ⟨a66743, trivial, a66742, trivial⟩

theorem a66745 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66745 ⟨trivial, a66744, trivial⟩

theorem a66746 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1668.g66746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66747 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1668.g66747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66748 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66748 ⟨trivial, a66747, trivial⟩

theorem a66749 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1668.g66749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66750 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1668.g66750 ⟨a66749, a66748, trivial, trivial, trivial, trivial, trivial, a66746, trivial⟩

theorem a66751 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block1668.g66751 ⟨a66750, a66745, a66741, a66740, trivial, trivial⟩

theorem a66752 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1668.g66752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66753 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1668.g66753 ⟨a66752, trivial, trivial, trivial, trivial⟩

theorem a66754 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66754 ⟨trivial, a66753, trivial⟩

theorem a66755 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1668.g66755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66756 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1668.g66756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66757 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1668.g66757 ⟨trivial, a66756, trivial⟩

theorem a66758 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1668.g66758 ⟨trivial, a66757, trivial, trivial, trivial, trivial, a66755, trivial⟩

theorem a66759 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1668.g66759 ⟨a66758, a66754, trivial, trivial, trivial, trivial⟩

theorem a66760 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66760 ⟨trivial, a66759, trivial⟩

theorem a66761 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1669.g66761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66762 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66762 ⟨trivial, a66761, trivial⟩

theorem a66763 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1669.g66763 ⟨trivial, a66762, trivial, trivial, trivial, trivial, trivial⟩

theorem a66764 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1669.g66764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66765 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66765 ⟨trivial, a66764, trivial⟩

theorem a66766 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1669.g66766 ⟨trivial, a66765, trivial, trivial, trivial, a66763, trivial⟩

theorem a66767 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1669.g66767 ⟨a66766, a66760, trivial, trivial, trivial, a66751, trivial⟩

theorem a66768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1669.g66768 ⟨a66767, a66739, trivial, trivial, a66720, trivial⟩

theorem a66769 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1669.g66769 ⟨a66768, a66682, trivial⟩

theorem a66770 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1669.g66770 ⟨a66769, trivial⟩

theorem a66771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1669.g66771 ⟨trivial, trivial, trivial⟩

theorem a66772 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66772 ⟨trivial, a66771, trivial⟩

theorem a66773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1669.g66773 ⟨trivial, trivial, trivial⟩

theorem a66774 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1669.g66774 ⟨trivial, trivial, trivial, trivial, a66773, trivial⟩

theorem a66775 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1669.g66775 ⟨a66774, a66772, trivial, trivial⟩

theorem a66776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1669.g66776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66777 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1669.g66777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1669.g66778 ⟨a66777, trivial, trivial, trivial, a66776, trivial⟩

theorem a66779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1669.g66779 ⟨a66778, a66775, trivial⟩

theorem a66780 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1669.g66780 ⟨a66779, trivial⟩

theorem a66781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1669.g66781 ⟨a66780, a66770, trivial⟩

theorem a66782 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1669.g66782 ⟨trivial, trivial, trivial⟩

theorem a66783 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1669.g66783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66784 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1669.g66784 ⟨a66783, trivial, trivial, trivial, a66782, trivial⟩

theorem a66785 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1669.g66785 ⟨a66784, trivial, trivial, trivial, trivial⟩

theorem a66786 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1669.g66786 ⟨trivial, trivial, trivial⟩

theorem a66787 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66787 ⟨trivial, a66786, trivial⟩

theorem a66788 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1669.g66788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66789 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1669.g66789 ⟨a66788, a66787, trivial, trivial, trivial, trivial⟩

theorem a66790 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1669.g66790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66791 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66791 ⟨trivial, a66790, trivial⟩

theorem a66792 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1669.g66792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66793 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1669.g66793 ⟨trivial, trivial, trivial, trivial, trivial, a66792, trivial⟩

theorem a66794 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1669.g66794 ⟨a66793, a66791, trivial, trivial, trivial, a66789, trivial⟩

theorem a66795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1669.g66795 ⟨a66794, trivial, a66785, trivial⟩

theorem a66796 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1669.g66796 ⟨trivial, trivial, trivial⟩

theorem a66797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1669.g66797 ⟨a66796, a66795, trivial⟩

theorem a66798 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1669.g66798 ⟨trivial, trivial, trivial⟩

theorem a66799 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1669.g66799 ⟨trivial, a66798, trivial⟩

theorem a66800 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1670.g66800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66801 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1670.g66801 ⟨a66800, a66799, trivial, trivial, trivial, trivial⟩

theorem a66802 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1670.g66802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66803 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1670.g66803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66802, trivial⟩

theorem a66804 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1670.g66804 ⟨a66803, trivial, a66801, trivial⟩

theorem a66805 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1670.g66805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66806 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1670.g66806 ⟨a66805, trivial, trivial, trivial, trivial, trivial⟩

theorem a66807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1670.g66807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66808 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66808 ⟨trivial, a66807, trivial⟩

theorem a66809 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1670.g66809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66810 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1670.g66810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66809, trivial⟩

theorem a66811 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1670.g66811 ⟨a66810, a66808, trivial, a66806, trivial⟩

theorem a66812 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66812 ⟨trivial, a66811, trivial⟩

theorem a66813 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1670.g66813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66814 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1670.g66814 ⟨trivial, trivial, trivial, a66813, trivial⟩

theorem a66815 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1670.g66815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66816 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66816 ⟨trivial, a66815, trivial⟩

theorem a66817 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1670.g66817 ⟨trivial, a66816, trivial, trivial, trivial, trivial, a66814, trivial⟩

theorem a66818 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1670.g66818 ⟨a66817, a66812, trivial, trivial, trivial, a66804, trivial⟩

theorem a66819 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1670.g66819 ⟨a66818, a66797, trivial, trivial⟩

theorem a66820 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1670.g66820 ⟨trivial, trivial, trivial⟩

theorem a66821 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1670.g66821 ⟨trivial, a66820, trivial, trivial⟩

theorem a66822 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1670.g66822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1670.g66823 ⟨a66822, trivial, trivial, trivial, trivial⟩

theorem a66824 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1670.g66824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66825 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1670.g66825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66824, trivial⟩

theorem a66826 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1670.g66826 ⟨a66825, trivial, a66823, trivial⟩

theorem a66827 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66827 ⟨trivial, a66826, trivial⟩

theorem a66828 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1670.g66828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66829 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1670.g66829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66830 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66830 ⟨trivial, a66829, trivial⟩

theorem a66831 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1670.g66831 ⟨trivial, a66830, trivial, trivial, trivial, trivial, trivial, a66828, trivial⟩

theorem a66832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1670.g66832 ⟨a66831, a66827, a66821, trivial, trivial⟩

theorem a66833 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1670.g66833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66834 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1670.g66834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66835 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1670.g66835 ⟨a66834, trivial, trivial, a66833, trivial⟩

theorem a66836 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66836 ⟨trivial, a66835, trivial⟩

theorem a66837 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1670.g66837 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66838 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1670.g66838 ⟨trivial, a66837, trivial⟩

theorem a66839 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1670.g66839 ⟨trivial, a66838, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66840 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1671.g66840 ⟨a66839, a66836, trivial, trivial, trivial⟩

theorem a66841 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66841 ⟨trivial, a66840, trivial⟩

theorem a66842 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1671.g66842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66843 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66843 ⟨trivial, a66842, trivial⟩

theorem a66844 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1671.g66844 ⟨trivial, a66843, trivial, trivial, trivial, trivial⟩

theorem a66845 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1671.g66845 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66846 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66846 ⟨trivial, a66845, trivial⟩

theorem a66847 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1671.g66847 ⟨trivial, a66846, trivial, trivial, trivial, trivial⟩

theorem a66848 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66848 ⟨trivial, a66847, trivial⟩

theorem a66849 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1671.g66849 ⟨trivial, a66848, trivial, trivial, trivial, trivial, a66844, trivial⟩

theorem a66850 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1671.g66850 ⟨a66849, a66841, trivial, trivial, a66832, trivial⟩

theorem a66851 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1671.g66851 ⟨a66850, a66819, trivial⟩

theorem a66852 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1671.g66852 ⟨a66851, trivial⟩

theorem a66853 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1671.g66853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66854 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66854 ⟨trivial, a66853, trivial⟩

theorem a66855 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1671.g66855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66856 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1671.g66856 ⟨a66855, a66854, trivial, trivial, trivial, trivial⟩

theorem a66857 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1671.g66857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66858 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66858 ⟨trivial, a66857, trivial⟩

theorem a66859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66859 ⟨trivial, a66858, trivial⟩

theorem a66860 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1671.g66860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66861 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1671.g66861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66862 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66862 ⟨trivial, a66861, trivial⟩

theorem a66863 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1671.g66863 ⟨trivial, a66862, trivial, trivial, trivial, trivial, a66860, trivial⟩

theorem a66864 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1671.g66864 ⟨a66863, a66859, a66856, trivial⟩

theorem a66865 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66865 ⟨trivial, a66864, trivial⟩

theorem a66866 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1671.g66866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66867 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1671.g66867 ⟨trivial, trivial, a66866, trivial⟩

theorem a66868 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1671.g66868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66869 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1671.g66869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66870 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66870 ⟨trivial, a66869, trivial⟩

theorem a66871 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1671.g66871 ⟨trivial, a66870, trivial, a66868, trivial⟩

theorem a66872 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66872 ⟨trivial, a66871, trivial⟩

theorem a66873 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1671.g66873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66874 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1671.g66874 ⟨a66873, a66872, trivial, trivial, trivial, a66867, trivial⟩

theorem a66875 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1671.g66875 ⟨a66874, a66865, trivial, trivial⟩

theorem a66876 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1671.g66876 ⟨trivial, trivial, trivial, trivial⟩

theorem a66877 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1671.g66877 ⟨trivial, a66876, trivial⟩

theorem a66878 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1671.g66878 ⟨trivial, a66877, trivial, trivial, trivial⟩

theorem a66879 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1671.g66879 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
