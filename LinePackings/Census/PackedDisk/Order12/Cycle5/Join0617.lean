module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2468
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2469
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2470
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2471
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0613
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0616

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a98720 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98720 ⟨trivial, a98719, trivial⟩

theorem a98721 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2468.g98721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98722 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2468.g98722 ⟨a98721, a98720, a98717, trivial⟩

theorem a98723 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98723 ⟨trivial, a98722, trivial⟩

theorem a98724 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2468.g98724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98725 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2468.g98725 ⟨a98724, a98723, trivial, a98713, trivial, trivial, trivial, a98710, trivial⟩

theorem a98726 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2468.g98726 ⟨a98725, a98703, a98670, a98659, trivial⟩

theorem a98727 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2468.g98727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98728 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98728 ⟨trivial, a98727, trivial⟩

theorem a98729 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2468.g98729 ⟨a98728, a98726, trivial⟩

theorem a98730 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2468.g98730 ⟨trivial, trivial, trivial⟩

theorem a98731 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2468.g98731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2468.g98732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98733 ⟨trivial, a98732, trivial⟩

theorem a98734 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2468.g98734 ⟨trivial, a98733, trivial, trivial⟩

theorem a98735 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98735 ⟨trivial, a98734, trivial⟩

theorem a98736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98736 ⟨trivial, a98735, trivial⟩

theorem a98737 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98737 ⟨trivial, a98736, trivial⟩

theorem a98738 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2468.g98738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98739 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2468.g98739 ⟨a98738, a98737, a98731, a98730, trivial⟩

theorem a98740 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2468.g98740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98741 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2468.g98741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98742 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2468.g98742 ⟨trivial, trivial, a98741, trivial⟩

theorem a98743 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2468.g98743 ⟨trivial, trivial, trivial, trivial⟩

theorem a98744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98744 ⟨trivial, a98743, trivial⟩

theorem a98745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98745 ⟨trivial, a98744, trivial⟩

theorem a98746 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2468.g98746 ⟨trivial, a98745, trivial, trivial⟩

theorem a98747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2468.g98747 ⟨trivial, trivial, trivial, trivial⟩

theorem a98748 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2468.g98748 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2468.g98749 ⟨a98748, a98747, trivial, trivial⟩

theorem a98750 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98750 ⟨trivial, a98749, trivial⟩

theorem a98751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2468.g98751 ⟨trivial, trivial, trivial⟩

theorem a98752 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98752 ⟨trivial, a98751, trivial⟩

theorem a98753 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2468.g98753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98754 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2468.g98754 ⟨a98753, a98752, a98750, trivial⟩

theorem a98755 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98755 ⟨trivial, a98754, trivial⟩

theorem a98756 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2468.g98756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98757 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2468.g98757 ⟨a98756, a98755, trivial, trivial, a98746, trivial⟩

theorem a98758 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2468.g98758 ⟨trivial, a98757, trivial⟩

theorem a98759 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2468.g98759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98760 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2469.g98760 ⟨a98759, a98758, a98742, a98740, trivial, trivial, trivial, trivial, a98739, trivial⟩

theorem a98761 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2469.g98761 ⟨a98760, a98729, a98642, a98626, a98621, trivial, trivial, a98620, trivial⟩

theorem a98762 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2469.g98762 ⟨a98761, a98561, a98151, a98118, a98097, trivial⟩

theorem a98763 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98763 ⟨trivial, trivial, trivial⟩

theorem a98764 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98764 ⟨trivial, trivial, trivial⟩

theorem a98765 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98765 ⟨trivial, a98764, trivial⟩

theorem a98766 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2469.g98766 ⟨trivial, a98765, trivial, a98763, trivial⟩

theorem a98767 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2469.g98767 ⟨trivial, trivial, trivial, trivial⟩

theorem a98768 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98768 ⟨trivial, trivial, trivial⟩

theorem a98769 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98769 ⟨trivial, a98768, trivial⟩

theorem a98770 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 17 Block2469.g98770 ⟨trivial, a98769, a98767, a98766, trivial, trivial⟩

theorem a98771 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98771 ⟨trivial, trivial, trivial⟩

theorem a98772 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2469.g98772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2469.g98773 ⟨a98772, trivial, a98771, trivial⟩

theorem a98774 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98774 ⟨trivial, trivial, trivial⟩

theorem a98775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98775 ⟨trivial, trivial, trivial⟩

theorem a98776 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98776 ⟨trivial, a98775, trivial⟩

theorem a98777 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2469.g98777 ⟨trivial, trivial, trivial, trivial⟩

theorem a98778 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98778 ⟨trivial, a98777, trivial⟩

theorem a98779 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2469.g98779 ⟨trivial, a98778, trivial, trivial, trivial, trivial, trivial⟩

theorem a98780 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2469.g98780 ⟨a98779, a98776, a98774, trivial⟩

theorem a98781 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2469.g98781 ⟨trivial, trivial, a98780, trivial⟩

theorem a98782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2469.g98782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98783 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2469.g98783 ⟨a98782, trivial, trivial⟩

theorem a98784 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2469.g98784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98785 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2469.g98785 ⟨a98784, trivial, a98783, trivial⟩

theorem a98786 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98786 ⟨trivial, a98785, trivial⟩

theorem a98787 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2469.g98787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98788 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2469.g98788 ⟨a98787, a98786, a98781, a98773, trivial⟩

theorem a98789 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2469.g98789 ⟨trivial, trivial, trivial, trivial⟩

theorem a98790 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block2469.g98790 ⟨trivial, trivial, a98789, trivial, trivial, trivial⟩

theorem a98791 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2469.g98791 ⟨a98790, trivial, trivial⟩

theorem a98792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2469.g98792 ⟨a98791, trivial, trivial⟩

theorem a98793 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98793 ⟨trivial, trivial, trivial⟩

theorem a98794 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98794 ⟨trivial, a98793, trivial⟩

theorem a98795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98795 ⟨trivial, a98794, trivial⟩

theorem a98796 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98796 ⟨trivial, trivial, trivial⟩

theorem a98797 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2469.g98797 ⟨trivial, a98796, trivial⟩

theorem a98798 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2469.g98798 ⟨trivial, a98797, trivial, trivial⟩

theorem a98799 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2469.g98799 ⟨trivial, trivial, trivial⟩

theorem a98800 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2470.g98800 ⟨a98799, trivial⟩

theorem a98801 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2470.g98801 ⟨trivial, trivial, trivial, trivial⟩

theorem a98802 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2470.g98802 ⟨trivial, trivial, a98801, trivial, trivial, trivial, trivial, trivial⟩

theorem a98803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2470.g98803 ⟨a98802, a98800, a98798, trivial, trivial, a98795, trivial⟩

theorem a98804 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2470.g98804 ⟨a98803, a98792, trivial⟩

theorem a98805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2470.g98805 ⟨trivial, trivial, trivial⟩

theorem a98806 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2470.g98806 ⟨trivial, trivial, trivial⟩

theorem a98807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2470.g98807 ⟨a98806, trivial⟩

theorem a98808 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98808 ⟨trivial, a98807, trivial⟩

theorem a98809 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98809 ⟨trivial, a98808, trivial⟩

theorem a98810 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2470.g98810 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98811 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2470.g98811 ⟨a98810, a98809, trivial⟩

theorem a98812 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98812 ⟨trivial, a98811, trivial⟩

theorem a98813 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2470.g98813 ⟨trivial, a98812, a98805, trivial⟩

theorem a98814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2470.g98814 ⟨trivial, trivial, trivial⟩

theorem a98815 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2470.g98815 ⟨a98814, trivial⟩

theorem a98816 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98816 ⟨trivial, a98815, trivial⟩

theorem a98817 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98817 ⟨trivial, a98816, trivial⟩

theorem a98818 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2470.g98818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98819 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2470.g98819 ⟨a98818, trivial, trivial, trivial, trivial, trivial⟩

theorem a98820 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2470.g98820 ⟨a98819, a98817, trivial⟩

theorem a98821 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2470.g98821 ⟨a98820, trivial⟩

theorem a98822 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2470.g98822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98823 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2470.g98823 ⟨a98822, trivial, trivial, trivial⟩

theorem a98824 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2470.g98824 ⟨trivial, trivial, trivial, trivial⟩

theorem a98825 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2470.g98825 ⟨trivial, trivial, trivial, trivial⟩

theorem a98826 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98826 ⟨trivial, a98825, trivial⟩

theorem a98827 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2470.g98827 ⟨trivial, a98826, a98824, trivial⟩

theorem a98828 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2470.g98828 ⟨trivial, trivial, trivial, trivial⟩

theorem a98829 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2470.g98829 ⟨a98828, trivial⟩

theorem a98830 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2470.g98830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98831 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2470.g98831 ⟨a98830, a98829, a98827, trivial, trivial, trivial, a98823, trivial⟩

theorem a98832 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2470.g98832 ⟨a98831, a98821, a98813, a98804, trivial⟩

theorem a98833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2470.g98833 ⟨trivial, trivial, trivial, trivial⟩

theorem a98834 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2470.g98834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2470.g98835 ⟨a98834, trivial, trivial, a98833, trivial⟩

theorem a98836 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2470.g98836 ⟨trivial, a98835, trivial⟩

theorem a98837 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2470.g98837 ⟨a98836, trivial⟩

theorem a98838 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2470.g98838 ⟨trivial, trivial, trivial, trivial⟩

theorem a98839 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2470.g98839 ⟨trivial, trivial, trivial, a98838, trivial⟩

theorem a98840 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2471.g98840 ⟨trivial, trivial, trivial, trivial⟩

theorem a98841 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2471.g98841 ⟨trivial, trivial, trivial, a98840, trivial⟩

theorem a98842 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2471.g98842 ⟨trivial, a98841, trivial⟩

theorem a98843 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2471.g98843 ⟨trivial, a98842, a98839, trivial⟩

theorem a98844 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2471.g98844 ⟨a98843, a98837, a98832, trivial⟩

theorem a98845 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2471.g98845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98846 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2471.g98846 ⟨trivial, a98845, trivial⟩

theorem a98847 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2471.g98847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98848 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2471.g98848 ⟨a98847, a98846, trivial, trivial, trivial⟩

theorem a98849 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2471.g98849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98850 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2471.g98850 ⟨a98849, a98848, trivial⟩

theorem a98851 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2471.g98851 ⟨a98850, trivial⟩

theorem a98852 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2471.g98852 ⟨trivial, a98851, trivial⟩

theorem a98853 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2471.g98853 ⟨trivial, trivial, trivial⟩

theorem a98854 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2471.g98854 ⟨a98853, trivial⟩

theorem a98855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2471.g98855 ⟨trivial, a98854, trivial, trivial, trivial⟩

theorem a98856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2471.g98856 ⟨a98855, a98852, trivial⟩

theorem a98857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2471.g98857 ⟨a98856, trivial⟩

theorem a98858 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2471.g98858 ⟨trivial, trivial, trivial⟩

theorem a98859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2471.g98859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98860 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2471.g98860 ⟨a98859, trivial, trivial⟩

theorem a98861 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2471.g98861 ⟨trivial, trivial, trivial, trivial⟩

theorem a98862 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2471.g98862 ⟨trivial, a98861, trivial⟩

theorem a98863 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2471.g98863 ⟨trivial, a98862, trivial, trivial, trivial, trivial, trivial⟩

theorem a98864 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2471.g98864 ⟨a98863, a98860, trivial⟩

theorem a98865 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2471.g98865 ⟨trivial, a98864, trivial⟩

theorem a98866 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2471.g98866 ⟨trivial, a98865, a98858, trivial⟩

theorem a98867 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2471.g98867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98868 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2471.g98868 ⟨a98867, trivial⟩

theorem a98869 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2471.g98869 ⟨trivial, trivial, a98868, trivial, trivial⟩

theorem a98870 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2471.g98870 ⟨trivial, trivial, trivial, trivial⟩

theorem a98871 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2471.g98871 ⟨trivial, trivial, trivial, trivial⟩

theorem a98872 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2471.g98872 ⟨trivial, a98871, trivial⟩

theorem a98873 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2471.g98873 ⟨trivial, a98872, a98870, trivial⟩

theorem a98874 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2471.g98874 ⟨a98873, trivial⟩

theorem a98875 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2471.g98875 ⟨trivial, a98874, trivial, trivial⟩

theorem a98876 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 51 Block2471.g98876 ⟨trivial, trivial, a98875, a98869, trivial, trivial, trivial⟩

theorem a98877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2471.g98877 ⟨a98876, a98866, trivial, trivial⟩

theorem a98878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2471.g98878 ⟨a98877, a98857, trivial⟩

theorem a98879 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2471.g98879 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
