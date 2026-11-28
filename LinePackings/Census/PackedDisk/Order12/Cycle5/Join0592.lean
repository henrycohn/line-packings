module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2368
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2369
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2370
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2371
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0586
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0589
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0590
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0591

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a94720 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94720 ⟨trivial, a94719, trivial⟩

theorem a94721 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94721 ⟨trivial, trivial, trivial, trivial⟩

theorem a94722 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94722 ⟨trivial, a94721, trivial⟩

theorem a94723 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2368.g94723 ⟨trivial, a94722, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94724 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2368.g94724 ⟨a94723, a94720, trivial, trivial⟩

theorem a94725 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94725 ⟨trivial, trivial, trivial, trivial⟩

theorem a94726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94726 ⟨trivial, trivial, trivial, trivial⟩

theorem a94727 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94727 ⟨trivial, trivial, trivial, trivial⟩

theorem a94728 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2368.g94728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94729 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2368.g94729 ⟨a94728, trivial, a94727, trivial, trivial, trivial, a94726, trivial⟩

theorem a94730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2368.g94730 ⟨a94729, trivial, trivial⟩

theorem a94731 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94731 ⟨trivial, a94730, trivial⟩

theorem a94732 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2368.g94732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94733 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94733 ⟨trivial, trivial, trivial, trivial⟩

theorem a94734 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94734 ⟨trivial, a94733, trivial⟩

theorem a94735 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 183 Block2368.g94735 ⟨trivial, a94734, trivial, trivial, a94732, trivial, trivial, trivial, trivial⟩

theorem a94736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2368.g94736 ⟨a94735, a94731, trivial, trivial⟩

theorem a94737 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94737 ⟨trivial, a94736, trivial⟩

theorem a94738 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2368.g94738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94739 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2368.g94739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a94738, trivial⟩

theorem a94740 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2368.g94740 ⟨a94739, a94737, a94725, a94724, trivial⟩

theorem a94741 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94741 ⟨trivial, trivial, trivial, trivial⟩

theorem a94742 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94742 ⟨trivial, a94741, trivial⟩

theorem a94743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2368.g94743 ⟨trivial, a94742, trivial, trivial⟩

theorem a94744 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94744 ⟨trivial, a94743, trivial⟩

theorem a94745 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2368.g94745 ⟨trivial, trivial, a94744, trivial⟩

theorem a94746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94746 ⟨trivial, trivial, trivial, trivial⟩

theorem a94747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94747 ⟨trivial, a94746, trivial⟩

theorem a94748 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2368.g94748 ⟨trivial, a94747, trivial, trivial⟩

theorem a94749 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94749 ⟨trivial, a94748, trivial⟩

theorem a94750 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94750 ⟨trivial, a94749, trivial⟩

theorem a94751 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2368.g94751 ⟨trivial, a94750, a94745, trivial⟩

theorem a94752 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2368.g94752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2368.g94753 ⟨a94752, trivial, trivial⟩

theorem a94754 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94754 ⟨trivial, a94753, trivial⟩

theorem a94755 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2368.g94755 ⟨trivial, a94754, trivial, trivial, trivial⟩

theorem a94756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2368.g94756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94757 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2368.g94757 ⟨trivial, a94756, trivial⟩

theorem a94758 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2368.g94758 ⟨trivial, a94757, a94755, trivial⟩

theorem a94759 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2368.g94759 ⟨trivial, trivial, trivial, trivial⟩

theorem a94760 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94760 ⟨trivial, a94759, trivial⟩

theorem a94761 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2369.g94761 ⟨a94760, trivial⟩

theorem a94762 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94762 ⟨trivial, trivial, trivial, trivial⟩

theorem a94763 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94763 ⟨trivial, trivial, trivial, trivial⟩

theorem a94764 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94764 ⟨trivial, a94763, trivial⟩

theorem a94765 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2369.g94765 ⟨trivial, a94764, a94762, trivial⟩

theorem a94766 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2369.g94766 ⟨a94765, a94761, a94758, trivial⟩

theorem a94767 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2369.g94767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2369.g94768 ⟨a94767, trivial, trivial⟩

theorem a94769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2369.g94769 ⟨trivial, trivial, a94768, trivial⟩

theorem a94770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94770 ⟨trivial, trivial, trivial, trivial⟩

theorem a94771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2369.g94771 ⟨trivial, trivial, a94770, trivial⟩

theorem a94772 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2369.g94772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94773 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2369.g94773 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94774 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94774 ⟨trivial, trivial, trivial, trivial⟩

theorem a94775 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2369.g94775 ⟨trivial, trivial, trivial⟩

theorem a94776 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94776 ⟨trivial, a94775, trivial⟩

theorem a94777 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2369.g94777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94778 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2369.g94778 ⟨a94777, a94776, a94774, a94773, a94772, trivial, trivial, a94771, trivial⟩

theorem a94779 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2369.g94779 ⟨a94778, trivial, trivial⟩

theorem a94780 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94780 ⟨trivial, a94779, trivial⟩

theorem a94781 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2369.g94781 ⟨trivial, trivial, trivial⟩

theorem a94782 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94782 ⟨trivial, a94781, trivial⟩

theorem a94783 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2369.g94783 ⟨trivial, a94782, trivial, trivial⟩

theorem a94784 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94784 ⟨trivial, a94783, trivial⟩

theorem a94785 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2369.g94785 ⟨trivial, a94784, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94786 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2369.g94786 ⟨a94785, a94780, a94769, trivial, trivial⟩

theorem a94787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94787 ⟨trivial, trivial, trivial, trivial⟩

theorem a94788 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2369.g94788 ⟨trivial, trivial, a94787, trivial⟩

theorem a94789 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2369.g94789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2369.g94790 ⟨a94789, trivial, trivial⟩

theorem a94791 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2369.g94791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94792 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2369.g94792 ⟨a94791, trivial, trivial⟩

theorem a94793 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2369.g94793 ⟨trivial, a94792, trivial⟩

theorem a94794 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2369.g94794 ⟨trivial, a94793, a94790, trivial⟩

theorem a94795 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94795 ⟨trivial, trivial, trivial, trivial⟩

theorem a94796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2369.g94796 ⟨trivial, trivial, a94795, trivial⟩

theorem a94797 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94797 ⟨trivial, trivial, trivial, trivial⟩

theorem a94798 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2369.g94798 ⟨trivial, trivial, trivial, trivial⟩

theorem a94799 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2369.g94799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94800 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 78 Block2370.g94800 ⟨a94799, trivial, a94798, a94797, trivial, trivial, trivial, a94796, trivial⟩

theorem a94801 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2370.g94801 ⟨a94800, trivial, trivial⟩

theorem a94802 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94802 ⟨trivial, a94801, trivial⟩

theorem a94803 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2370.g94803 ⟨trivial, trivial, trivial, trivial⟩

theorem a94804 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94804 ⟨trivial, a94803, trivial⟩

theorem a94805 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2370.g94805 ⟨trivial, a94804, trivial, trivial⟩

theorem a94806 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2370.g94806 ⟨trivial, trivial, trivial, trivial⟩

theorem a94807 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94807 ⟨trivial, a94806, trivial⟩

theorem a94808 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 159 Block2370.g94808 ⟨trivial, a94807, a94805, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94809 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2370.g94809 ⟨a94808, a94802, a94794, trivial, trivial⟩

theorem a94810 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94810 ⟨trivial, a94809, trivial⟩

theorem a94811 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2370.g94811 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94812 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2370.g94812 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94813 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94813 ⟨trivial, a94812, trivial⟩

theorem a94814 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2370.g94814 ⟨trivial, a94813, trivial, trivial, trivial, trivial, a94811, trivial⟩

theorem a94815 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2370.g94815 ⟨a94814, a94810, a94788, a94786, trivial⟩

theorem a94816 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2370.g94816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94817 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94817 ⟨trivial, a94816, trivial⟩

theorem a94818 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2370.g94818 ⟨a94817, a94815, trivial⟩

theorem a94819 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2370.g94819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94820 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2370.g94820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94821 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94821 ⟨trivial, a94820, trivial⟩

theorem a94822 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2370.g94822 ⟨trivial, a94821, trivial, trivial, a94819, trivial⟩

theorem a94823 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2370.g94823 ⟨trivial, trivial, trivial, trivial⟩

theorem a94824 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2370.g94824 ⟨trivial, trivial, a94823, trivial⟩

theorem a94825 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2370.g94825 ⟨trivial, trivial, trivial, trivial⟩

theorem a94826 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94826 ⟨trivial, a94825, trivial⟩

theorem a94827 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2370.g94827 ⟨trivial, a94826, a94824, trivial⟩

theorem a94828 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2370.g94828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94829 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2370.g94829 ⟨trivial, trivial, a94828, trivial⟩

theorem a94830 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2370.g94830 ⟨trivial, trivial, trivial, trivial⟩

theorem a94831 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2370.g94831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94832 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2370.g94832 ⟨a94831, a94830, trivial, trivial⟩

theorem a94833 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94833 ⟨trivial, a94832, trivial⟩

theorem a94834 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2370.g94834 ⟨trivial, a94833, trivial, trivial, trivial, trivial⟩

theorem a94835 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2370.g94835 ⟨trivial, trivial, trivial⟩

theorem a94836 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2370.g94836 ⟨trivial, a94835, trivial, trivial⟩

theorem a94837 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2370.g94837 ⟨trivial, trivial, trivial, trivial⟩

theorem a94838 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2370.g94838 ⟨trivial, a94837, trivial, trivial⟩

theorem a94839 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2370.g94839 ⟨trivial, a94838, trivial⟩

theorem a94840 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2371.g94840 ⟨trivial, a94839, a94836, trivial, trivial, trivial⟩

theorem a94841 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94841 ⟨trivial, a94840, trivial⟩

theorem a94842 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2371.g94842 ⟨trivial, a94841, trivial, trivial, a94834, trivial⟩

theorem a94843 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94843 ⟨trivial, a94842, trivial⟩

theorem a94844 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2371.g94844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94845 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2371.g94845 ⟨a94844, a94843, a94829, a94827, trivial, trivial, trivial, trivial, a94822, trivial⟩

theorem a94846 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2371.g94846 ⟨a94845, a94818, a94766, a94751, trivial, trivial, trivial, a94740, trivial⟩

theorem a94847 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2371.g94847 ⟨a94846, a94710, a94440, trivial, trivial, a94411, trivial⟩

theorem a94848 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2371.g94848 ⟨a94847, a94267, a93829, trivial⟩

theorem a94849 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2371.g94849 ⟨trivial, trivial, trivial, trivial⟩

theorem a94850 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2371.g94850 ⟨trivial, trivial, trivial⟩

theorem a94851 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2371.g94851 ⟨a94850, trivial⟩

theorem a94852 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2371.g94852 ⟨trivial, a94851, trivial, trivial, trivial⟩

theorem a94853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2371.g94853 ⟨a94852, trivial, a94849, trivial⟩

theorem a94854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2371.g94854 ⟨a94853, trivial⟩

theorem a94855 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2371.g94855 ⟨trivial, trivial, trivial, trivial⟩

theorem a94856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2371.g94856 ⟨trivial, trivial, trivial, trivial⟩

theorem a94857 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94857 ⟨trivial, a94856, trivial⟩

theorem a94858 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2371.g94858 ⟨trivial, trivial, trivial⟩

theorem a94859 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94859 ⟨trivial, a94858, trivial⟩

theorem a94860 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2371.g94860 ⟨trivial, a94859, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94861 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2371.g94861 ⟨a94860, a94857, trivial⟩

theorem a94862 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94862 ⟨trivial, a94861, trivial⟩

theorem a94863 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2371.g94863 ⟨trivial, trivial, trivial, trivial⟩

theorem a94864 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94864 ⟨trivial, a94863, trivial⟩

theorem a94865 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2371.g94865 ⟨trivial, a94864, trivial, trivial, trivial, trivial, trivial⟩

theorem a94866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2371.g94866 ⟨a94865, a94862, a94855, trivial, trivial⟩

theorem a94867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2371.g94867 ⟨a94866, a94854, trivial⟩

theorem a94868 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2371.g94868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94869 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2371.g94869 ⟨a94868, trivial, trivial⟩

theorem a94870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2371.g94870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94871 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2371.g94871 ⟨a94870, trivial, trivial⟩

theorem a94872 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94872 ⟨trivial, a94871, trivial⟩

theorem a94873 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2371.g94873 ⟨trivial, a94872, trivial, trivial⟩

theorem a94874 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94874 ⟨trivial, a94873, trivial⟩

theorem a94875 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2371.g94875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94876 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2371.g94876 ⟨trivial, a94875, trivial⟩

theorem a94877 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2371.g94877 ⟨trivial, a94876, trivial, trivial, trivial, trivial, trivial⟩

theorem a94878 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2371.g94878 ⟨a94877, a94874, trivial, trivial, a94869, trivial⟩

theorem a94879 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2371.g94879 ⟨a94878, a94867, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
