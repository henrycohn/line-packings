module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0144
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0145
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0146
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0147
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0033
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0034
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0035

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a5760 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5760 ⟨trivial, a5759, trivial⟩

theorem a5761 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5761 ⟨trivial, a5760, trivial⟩

theorem a5762 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0144.g5762 ⟨trivial, trivial, trivial, trivial⟩

theorem a5763 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0144.g5763 ⟨trivial, trivial, a5762, trivial⟩

theorem a5764 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5764 ⟨trivial, a5763, trivial⟩

theorem a5765 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0144.g5765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5766 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0144.g5766 ⟨a5765, a5764, trivial, trivial, trivial, trivial⟩

theorem a5767 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5767 ⟨trivial, a5766, trivial⟩

theorem a5768 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0144.g5768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5769 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0144.g5769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5768, trivial⟩

theorem a5770 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0144.g5770 ⟨a5769, a5767, a5761, trivial, trivial, trivial, trivial, a5755, trivial⟩

theorem a5771 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0144.g5771 ⟨a5770, a5740, a5717, a5697, trivial, trivial, trivial, a5693, trivial⟩

theorem a5772 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0144.g5772 ⟨a5771, a5629, a5555, a5473, trivial, trivial, a5461, trivial⟩

theorem a5773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0144.g5773 ⟨a5772, a5305, trivial, trivial⟩

theorem a5774 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0144.g5774 ⟨trivial, trivial, trivial⟩

theorem a5775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5775 ⟨trivial, a5774, trivial⟩

theorem a5776 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0144.g5776 ⟨trivial, trivial, trivial⟩

theorem a5777 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0144.g5777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5778 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0144.g5778 ⟨a5777, trivial, a5776, trivial⟩

theorem a5779 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0144.g5779 ⟨trivial, trivial, trivial⟩

theorem a5780 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5780 ⟨trivial, a5779, trivial⟩

theorem a5781 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0144.g5781 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5782 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0144.g5782 ⟨trivial, trivial, trivial, trivial, trivial, a5781, trivial⟩

theorem a5783 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0144.g5783 ⟨a5782, a5780, trivial, trivial, trivial, a5778, trivial⟩

theorem a5784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0144.g5784 ⟨a5783, a5775, trivial, trivial⟩

theorem a5785 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5785 ⟨trivial, a5784, trivial⟩

theorem a5786 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0144.g5786 ⟨trivial, trivial, trivial, trivial⟩

theorem a5787 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0144.g5787 ⟨a5786, a5785, trivial⟩

theorem a5788 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0144.g5788 ⟨trivial, trivial, trivial⟩

theorem a5789 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0144.g5789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5790 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5790 ⟨trivial, a5789, trivial⟩

theorem a5791 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0144.g5791 ⟨trivial, trivial, a5790, trivial⟩

theorem a5792 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0144.g5792 ⟨trivial, trivial, trivial, trivial⟩

theorem a5793 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5793 ⟨trivial, a5792, trivial⟩

theorem a5794 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0144.g5794 ⟨trivial, a5793, trivial, trivial, trivial, trivial, trivial, a5791, trivial⟩

theorem a5795 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0144.g5795 ⟨a5794, trivial, a5788, trivial, trivial⟩

theorem a5796 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0144.g5796 ⟨trivial, trivial, trivial⟩

theorem a5797 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0144.g5797 ⟨trivial, a5796, trivial⟩

theorem a5798 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0144.g5798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5799 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0144.g5799 ⟨a5798, a5797, trivial, trivial, trivial⟩

theorem a5800 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5800 ⟨trivial, a5799, trivial⟩

theorem a5801 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5801 ⟨trivial, a5800, trivial⟩

theorem a5802 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0145.g5802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5803 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0145.g5803 ⟨a5802, trivial, trivial, trivial⟩

theorem a5804 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0145.g5804 ⟨a5803, trivial⟩

theorem a5805 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0145.g5805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5806 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5806 ⟨trivial, trivial, trivial⟩

theorem a5807 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 222 Block0145.g5807 ⟨trivial, trivial, a5806, trivial, trivial, trivial, trivial, a5805, trivial⟩

theorem a5808 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0145.g5808 ⟨a5807, a5804, a5801, trivial, trivial, trivial, a5795, trivial⟩

theorem a5809 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0145.g5809 ⟨a5808, a5787, trivial, trivial⟩

theorem a5810 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5810 ⟨trivial, trivial, trivial⟩

theorem a5811 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0145.g5811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5812 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0145.g5812 ⟨a5811, a5810, trivial, trivial⟩

theorem a5813 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5813 ⟨trivial, a5812, trivial⟩

theorem a5814 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0145.g5814 ⟨a5813, a5809, trivial⟩

theorem a5815 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0145.g5815 ⟨a5814, a5773, trivial⟩

theorem a5816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5816 ⟨trivial, trivial, trivial⟩

theorem a5817 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5817 ⟨trivial, a5816, trivial⟩

theorem a5818 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5818 ⟨trivial, a5817, trivial⟩

theorem a5819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0145.g5819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5820 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5820 ⟨trivial, a5819, trivial⟩

theorem a5821 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0145.g5821 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5822 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0145.g5822 ⟨a5821, trivial, a5820, trivial⟩

theorem a5823 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5823 ⟨trivial, trivial, trivial⟩

theorem a5824 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5824 ⟨trivial, a5823, trivial⟩

theorem a5825 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0145.g5825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5826 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0145.g5826 ⟨trivial, trivial, trivial, trivial, trivial, a5825, trivial⟩

theorem a5827 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0145.g5827 ⟨a5826, a5824, trivial, trivial, trivial, a5822, trivial⟩

theorem a5828 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0145.g5828 ⟨a5827, a5818, trivial, trivial⟩

theorem a5829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5829 ⟨trivial, trivial, trivial⟩

theorem a5830 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5830 ⟨trivial, a5829, trivial⟩

theorem a5831 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5831 ⟨trivial, trivial, trivial⟩

theorem a5832 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0145.g5832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5833 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0145.g5833 ⟨a5832, trivial, a5831, trivial⟩

theorem a5834 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0145.g5834 ⟨trivial, trivial, trivial⟩

theorem a5835 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0145.g5835 ⟨trivial, a5834, trivial⟩

theorem a5836 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0145.g5836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5837 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0145.g5837 ⟨trivial, trivial, trivial, trivial, trivial, a5836, trivial⟩

theorem a5838 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0145.g5838 ⟨a5837, a5835, trivial, trivial, trivial, a5833, trivial⟩

theorem a5839 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0145.g5839 ⟨a5838, a5830, trivial, trivial⟩

theorem a5840 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5840 ⟨trivial, a5839, trivial⟩

theorem a5841 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0146.g5841 ⟨trivial, trivial, trivial, trivial⟩

theorem a5842 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0146.g5842 ⟨trivial, trivial, trivial, a5841, trivial⟩

theorem a5843 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0146.g5843 ⟨a5842, a5840, trivial, a5828, trivial⟩

theorem a5844 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0146.g5844 ⟨trivial, trivial, trivial⟩

theorem a5845 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5845 ⟨trivial, a5844, trivial⟩

theorem a5846 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5846 ⟨trivial, a5845, trivial⟩

theorem a5847 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0146.g5847 ⟨trivial, trivial, trivial⟩

theorem a5848 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0146.g5848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5849 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0146.g5849 ⟨a5848, trivial, a5847, trivial⟩

theorem a5850 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0146.g5850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5851 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0146.g5851 ⟨trivial, trivial, trivial, trivial, trivial, a5850, trivial⟩

theorem a5852 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0146.g5852 ⟨a5851, trivial, trivial, trivial, trivial, a5849, trivial⟩

theorem a5853 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0146.g5853 ⟨a5852, a5846, trivial, trivial⟩

theorem a5854 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5854 ⟨trivial, a5853, trivial⟩

theorem a5855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0146.g5855 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5856 ⟨trivial, a5855, trivial⟩

theorem a5857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5857 ⟨trivial, a5856, trivial⟩

theorem a5858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5858 ⟨trivial, a5857, trivial⟩

theorem a5859 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5859 ⟨trivial, a5858, trivial⟩

theorem a5860 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5860 ⟨trivial, a5859, trivial⟩

theorem a5861 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0146.g5861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5862 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0146.g5862 ⟨a5861, a5860, trivial, trivial⟩

theorem a5863 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0146.g5863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5864 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0146.g5864 ⟨trivial, trivial, trivial, trivial⟩

theorem a5865 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5865 ⟨trivial, a5864, trivial⟩

theorem a5866 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0146.g5866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5867 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 4 Block0146.g5867 ⟨a5866, a5865, trivial, a5863, a5862, trivial⟩

theorem a5868 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0146.g5868 ⟨a5867, a5854, a5843, trivial⟩

theorem a5869 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0146.g5869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0146.g5870 ⟨a5869, trivial, trivial, trivial, trivial, trivial⟩

theorem a5871 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5871 ⟨trivial, a5870, trivial⟩

theorem a5872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5872 ⟨trivial, a5871, trivial⟩

theorem a5873 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5873 ⟨trivial, a5872, trivial⟩

theorem a5874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0146.g5874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5875 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5875 ⟨trivial, a5874, trivial⟩

theorem a5876 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5876 ⟨trivial, a5875, trivial⟩

theorem a5877 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5877 ⟨trivial, a5876, trivial⟩

theorem a5878 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0146.g5878 ⟨trivial, a5877, trivial⟩

theorem a5879 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0146.g5879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5880 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5880 ⟨trivial, a5879, trivial⟩

theorem a5881 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5881 ⟨trivial, a5880, trivial⟩

theorem a5882 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5882 ⟨trivial, a5881, trivial⟩

theorem a5883 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0147.g5883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5882, trivial⟩

theorem a5884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0147.g5884 ⟨a5883, a5878, trivial, trivial, a5873, trivial⟩

theorem a5885 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0147.g5885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5886 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5886 ⟨trivial, a5885, trivial⟩

theorem a5887 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5887 ⟨trivial, a5886, trivial⟩

theorem a5888 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5888 ⟨trivial, a5887, trivial⟩

theorem a5889 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0147.g5889 ⟨trivial, trivial, trivial, trivial, trivial, a5888, trivial⟩

theorem a5890 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0147.g5890 ⟨a5889, a5884, trivial⟩

theorem a5891 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0147.g5891 ⟨trivial, trivial, trivial, trivial⟩

theorem a5892 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0147.g5892 ⟨trivial, a5891, trivial, trivial, trivial, trivial, trivial⟩

theorem a5893 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0147.g5893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5894 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5894 ⟨trivial, a5893, trivial⟩

theorem a5895 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0147.g5895 ⟨trivial, a5894, trivial, a5892, trivial⟩

theorem a5896 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5896 ⟨trivial, a5895, trivial⟩

theorem a5897 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0147.g5897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5898 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0147.g5898 ⟨a5897, trivial, a5896, trivial⟩

theorem a5899 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0147.g5899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5900 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5900 ⟨trivial, a5899, trivial⟩

theorem a5901 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0147.g5901 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0147.g5902 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0147.g5903 ⟨trivial, trivial, trivial, a5902, trivial⟩

theorem a5904 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5904 ⟨trivial, a5903, trivial⟩

theorem a5905 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0147.g5905 ⟨trivial, trivial, a5904, trivial⟩

theorem a5906 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5906 ⟨trivial, a5905, trivial⟩

theorem a5907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0147.g5907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5908 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5908 ⟨trivial, a5907, trivial⟩

theorem a5909 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0147.g5909 ⟨trivial, trivial, a5908, trivial⟩

theorem a5910 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0147.g5910 ⟨trivial, trivial, trivial, trivial⟩

theorem a5911 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0147.g5911 ⟨a5910, trivial⟩

theorem a5912 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0147.g5912 ⟨a5911, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a5909, trivial⟩

theorem a5913 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0147.g5913 ⟨a5912, a5906, trivial, a5901, a5900, trivial, trivial, a5898, trivial⟩

theorem a5914 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0147.g5914 ⟨a5913, trivial, a5890, trivial, trivial⟩

theorem a5915 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0147.g5915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5916 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5916 ⟨trivial, a5915, trivial⟩

theorem a5917 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0147.g5917 ⟨trivial, a5916, trivial, trivial⟩

theorem a5918 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0147.g5918 ⟨trivial, a5917, trivial⟩

theorem a5919 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0147.g5919 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
