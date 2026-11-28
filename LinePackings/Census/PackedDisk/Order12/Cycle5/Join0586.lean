module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2344
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2345
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2346
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2347
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0585

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a93760 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93760 ⟨trivial, trivial, trivial, trivial⟩

theorem a93761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2344.g93761 ⟨trivial, trivial, a93760, trivial⟩

theorem a93762 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93762 ⟨trivial, trivial, trivial, trivial⟩

theorem a93763 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2344.g93763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93764 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2344.g93764 ⟨trivial, trivial, a93763, trivial⟩

theorem a93765 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93765 ⟨trivial, a93764, trivial⟩

theorem a93766 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2344.g93766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93767 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2344.g93767 ⟨a93766, a93765, trivial, a93762, trivial, trivial, trivial, a93761, trivial⟩

theorem a93768 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2344.g93768 ⟨a93767, a93759, trivial, trivial⟩

theorem a93769 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93769 ⟨trivial, a93768, trivial⟩

theorem a93770 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2344.g93770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93771 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93771 ⟨trivial, trivial, trivial, trivial⟩

theorem a93772 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93772 ⟨trivial, a93771, trivial⟩

theorem a93773 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2344.g93773 ⟨trivial, a93772, trivial, trivial, trivial⟩

theorem a93774 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93774 ⟨trivial, a93773, trivial⟩

theorem a93775 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2344.g93775 ⟨trivial, a93774, trivial, trivial, trivial, trivial, trivial, trivial, a93770, trivial⟩

theorem a93776 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2344.g93776 ⟨a93775, a93769, trivial, trivial, trivial, trivial, a93752, trivial⟩

theorem a93777 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2344.g93777 ⟨a93776, a93748, trivial, trivial⟩

theorem a93778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2344.g93778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2344.g93779 ⟨a93778, trivial, trivial⟩

theorem a93780 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93780 ⟨trivial, a93779, trivial⟩

theorem a93781 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2344.g93781 ⟨trivial, a93780, trivial, trivial⟩

theorem a93782 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93782 ⟨trivial, a93781, trivial⟩

theorem a93783 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2344.g93783 ⟨a93782, a93777, trivial⟩

theorem a93784 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93784 ⟨trivial, trivial, trivial, trivial⟩

theorem a93785 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93785 ⟨trivial, trivial, trivial, trivial⟩

theorem a93786 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2344.g93786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93787 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2344.g93787 ⟨a93786, trivial, a93785, trivial, trivial, trivial, a93784, trivial⟩

theorem a93788 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2344.g93788 ⟨a93787, trivial, trivial⟩

theorem a93789 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93789 ⟨trivial, a93788, trivial⟩

theorem a93790 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93790 ⟨trivial, trivial, trivial, trivial⟩

theorem a93791 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2344.g93791 ⟨trivial, a93790, trivial⟩

theorem a93792 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2344.g93792 ⟨trivial, a93791, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93793 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2344.g93793 ⟨a93792, a93789, trivial, trivial⟩

theorem a93794 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2344.g93794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93795 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2344.g93795 ⟨trivial, trivial, trivial, trivial⟩

theorem a93796 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2344.g93796 ⟨a93795, trivial, a93794, trivial⟩

theorem a93797 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2344.g93797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2344.g93798 ⟨a93797, trivial, trivial⟩

theorem a93799 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2344.g93799 ⟨trivial, trivial, a93798, trivial⟩

theorem a93800 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2345.g93800 ⟨trivial, trivial, trivial, trivial⟩

theorem a93801 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2345.g93801 ⟨trivial, trivial, a93800, trivial⟩

theorem a93802 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2345.g93802 ⟨trivial, trivial, trivial, trivial⟩

theorem a93803 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2345.g93803 ⟨trivial, trivial, trivial⟩

theorem a93804 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93804 ⟨trivial, a93803, trivial⟩

theorem a93805 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2345.g93805 ⟨trivial, a93804, trivial, trivial⟩

theorem a93806 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2345.g93806 ⟨trivial, trivial, trivial, trivial⟩

theorem a93807 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93807 ⟨trivial, a93806, trivial⟩

theorem a93808 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2345.g93808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93809 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2345.g93809 ⟨a93808, a93807, a93805, a93802, trivial, trivial, trivial, a93801, trivial⟩

theorem a93810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2345.g93810 ⟨a93809, trivial, trivial, trivial⟩

theorem a93811 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93811 ⟨trivial, a93810, trivial⟩

theorem a93812 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2345.g93812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2345.g93813 ⟨trivial, trivial, trivial, trivial⟩

theorem a93814 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93814 ⟨trivial, a93813, trivial⟩

theorem a93815 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2345.g93815 ⟨trivial, a93814, trivial, trivial, trivial⟩

theorem a93816 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93816 ⟨trivial, a93815, trivial⟩

theorem a93817 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2345.g93817 ⟨trivial, a93816, trivial, trivial, trivial, trivial, trivial, a93812, trivial⟩

theorem a93818 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2345.g93818 ⟨a93817, a93811, a93799, trivial, trivial⟩

theorem a93819 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93819 ⟨trivial, a93818, trivial⟩

theorem a93820 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2345.g93820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93821 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2345.g93821 ⟨trivial, trivial, trivial, trivial⟩

theorem a93822 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2345.g93822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93823 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93823 ⟨trivial, a93822, trivial⟩

theorem a93824 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2345.g93824 ⟨trivial, a93823, trivial, trivial, trivial, trivial⟩

theorem a93825 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93825 ⟨trivial, a93824, trivial⟩

theorem a93826 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 86 Block2345.g93826 ⟨trivial, a93825, trivial, a93821, trivial, trivial, a93820, trivial⟩

theorem a93827 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2345.g93827 ⟨a93826, a93819, a93796, trivial, trivial, a93793, trivial⟩

theorem a93828 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2345.g93828 ⟨a93827, a93783, trivial, trivial, a93688, trivial⟩

theorem a93829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2345.g93829 ⟨a93828, a93638, trivial⟩

theorem a93830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2345.g93830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93831 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2345.g93831 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93832 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93832 ⟨trivial, a93831, trivial⟩

theorem a93833 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2345.g93833 ⟨trivial, a93832, trivial, trivial, trivial, a93830, trivial⟩

theorem a93834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2345.g93834 ⟨a93833, trivial, trivial⟩

theorem a93835 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93835 ⟨trivial, a93834, trivial⟩

theorem a93836 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2345.g93836 ⟨trivial, trivial, trivial, trivial⟩

theorem a93837 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2345.g93837 ⟨trivial, a93836, trivial⟩

theorem a93838 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2345.g93838 ⟨trivial, trivial, trivial, trivial, a93837, trivial⟩

theorem a93839 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2345.g93839 ⟨a93838, a93835, trivial⟩

theorem a93840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2346.g93840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93841 ⟨trivial, a93840, trivial⟩

theorem a93842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2346.g93842 ⟨trivial, a93841, trivial, trivial⟩

theorem a93843 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93843 ⟨trivial, a93842, trivial⟩

theorem a93844 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2346.g93844 ⟨trivial, trivial, trivial, trivial⟩

theorem a93845 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93845 ⟨trivial, a93844, trivial⟩

theorem a93846 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93846 ⟨trivial, a93845, trivial⟩

theorem a93847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2346.g93847 ⟨trivial, a93846, a93843, trivial⟩

theorem a93848 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2346.g93848 ⟨trivial, trivial, trivial⟩

theorem a93849 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2346.g93849 ⟨trivial, trivial, trivial⟩

theorem a93850 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2346.g93850 ⟨trivial, trivial, a93849, trivial⟩

theorem a93851 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93851 ⟨trivial, a93850, trivial⟩

theorem a93852 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2346.g93852 ⟨trivial, trivial, trivial, trivial⟩

theorem a93853 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2346.g93853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a93852, trivial⟩

theorem a93854 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2346.g93854 ⟨a93853, a93851, trivial, a93848, trivial, trivial, a93847, trivial⟩

theorem a93855 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2346.g93855 ⟨a93854, trivial, a93839, trivial⟩

theorem a93856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2346.g93856 ⟨trivial, trivial, trivial, trivial⟩

theorem a93857 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93857 ⟨trivial, a93856, trivial⟩

theorem a93858 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2346.g93858 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93859 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2346.g93859 ⟨a93858, a93857, trivial, trivial⟩

theorem a93860 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2346.g93860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93861 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2346.g93861 ⟨a93860, a93859, trivial⟩

theorem a93862 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2346.g93862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2346.g93863 ⟨a93862, trivial, trivial⟩

theorem a93864 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93864 ⟨trivial, a93863, trivial⟩

theorem a93865 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2346.g93865 ⟨trivial, a93864, trivial, trivial⟩

theorem a93866 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2346.g93866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93867 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2346.g93867 ⟨a93866, trivial, trivial⟩

theorem a93868 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93868 ⟨trivial, a93867, trivial⟩

theorem a93869 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2346.g93869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93870 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2346.g93870 ⟨a93869, a93868, a93865, trivial⟩

theorem a93871 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2346.g93871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2346.g93872 ⟨a93871, trivial, trivial, trivial, trivial⟩

theorem a93873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2346.g93873 ⟨trivial, a93872, trivial⟩

theorem a93874 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2346.g93874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93875 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2346.g93875 ⟨trivial, trivial, trivial, trivial, trivial, a93874, trivial⟩

theorem a93876 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2346.g93876 ⟨a93875, a93873, trivial, trivial⟩

theorem a93877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2346.g93877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2346.g93878 ⟨a93877, a93876, trivial⟩

theorem a93879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2346.g93879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93880 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2347.g93880 ⟨a93879, a93878, trivial⟩

theorem a93881 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2347.g93881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93882 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93882 ⟨trivial, a93881, trivial⟩

theorem a93883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2347.g93883 ⟨trivial, trivial, a93882, trivial⟩

theorem a93884 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2347.g93884 ⟨trivial, trivial, trivial, trivial⟩

theorem a93885 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2347.g93885 ⟨trivial, trivial, trivial, trivial⟩

theorem a93886 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93886 ⟨trivial, a93885, trivial⟩

theorem a93887 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93887 ⟨trivial, a93886, trivial⟩

theorem a93888 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2347.g93888 ⟨trivial, trivial, trivial, trivial⟩

theorem a93889 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2347.g93889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93888, trivial⟩

theorem a93890 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2347.g93890 ⟨a93889, a93887, a93884, trivial, trivial, a93883, trivial⟩

theorem a93891 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2347.g93891 ⟨a93890, a93880, trivial⟩

theorem a93892 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93892 ⟨trivial, a93891, trivial⟩

theorem a93893 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2347.g93893 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93894 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93894 ⟨trivial, a93893, trivial⟩

theorem a93895 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2347.g93895 ⟨trivial, a93894, trivial, trivial⟩

theorem a93896 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93896 ⟨trivial, a93895, trivial⟩

theorem a93897 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2347.g93897 ⟨trivial, trivial, a93896, trivial⟩

theorem a93898 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2347.g93898 ⟨trivial, trivial, trivial⟩

theorem a93899 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2347.g93899 ⟨trivial, trivial, a93898, trivial⟩

theorem a93900 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93900 ⟨trivial, a93899, trivial⟩

theorem a93901 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2347.g93901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93902 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2347.g93902 ⟨a93901, a93900, trivial, a93897, trivial⟩

theorem a93903 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2347.g93903 ⟨trivial, trivial, trivial, trivial⟩

theorem a93904 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93904 ⟨trivial, a93903, trivial⟩

theorem a93905 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2347.g93905 ⟨trivial, a93904, trivial, trivial⟩

theorem a93906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2347.g93906 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93907 ⟨trivial, a93906, trivial⟩

theorem a93908 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93908 ⟨trivial, a93907, trivial⟩

theorem a93909 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2347.g93909 ⟨trivial, trivial, trivial⟩

theorem a93910 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93910 ⟨trivial, a93909, trivial⟩

theorem a93911 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93911 ⟨trivial, a93910, trivial⟩

theorem a93912 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2347.g93912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93913 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2347.g93913 ⟨a93912, a93911, a93908, trivial⟩

theorem a93914 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2347.g93914 ⟨trivial, a93913, trivial⟩

theorem a93915 : GoodAt (mkPar 12 5) tab12 [0, 9, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2347.g93915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93916 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2347.g93916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a93915, trivial⟩

theorem a93917 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block2347.g93917 ⟨a93916, a93914, trivial, trivial, a93905, trivial, trivial, trivial, trivial, a93902, trivial⟩

theorem a93918 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2347.g93918 ⟨a93917, a93892, a93870, a93861, trivial, trivial, a93855, trivial⟩

theorem a93919 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2347.g93919 ⟨a93918, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
