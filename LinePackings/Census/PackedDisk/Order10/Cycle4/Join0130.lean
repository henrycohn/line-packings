module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0520
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0521
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0522
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0523
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0129

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a20800 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0520.g20800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20801 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0520.g20801 ⟨trivial, a20800, trivial⟩

theorem a20802 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0520.g20802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20803 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0520.g20803 ⟨a20802, a20801, trivial, trivial, trivial, trivial, a20799, trivial⟩

theorem a20804 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0520.g20804 ⟨a20803, a20796, a20789, trivial⟩

theorem a20805 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0520.g20805 ⟨trivial, trivial, trivial, trivial⟩

theorem a20806 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20806 ⟨a20805, trivial⟩

theorem a20807 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0520.g20807 ⟨a20806, a20804, trivial⟩

theorem a20808 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0520.g20808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20809 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0520.g20809 ⟨trivial, a20808, trivial⟩

theorem a20810 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0520.g20810 ⟨trivial, a20809, trivial, trivial, trivial, trivial⟩

theorem a20811 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0520.g20811 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20812 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0520.g20812 ⟨trivial, a20811, trivial⟩

theorem a20813 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0520.g20813 ⟨trivial, a20812, a20810, trivial⟩

theorem a20814 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0520.g20814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20815 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20815 ⟨a20814, trivial⟩

theorem a20816 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0520.g20816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20817 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0520.g20817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20818 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0520.g20818 ⟨trivial, a20817, trivial⟩

theorem a20819 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0520.g20819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20820 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0520.g20820 ⟨a20819, a20818, trivial, a20816, trivial⟩

theorem a20821 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20821 ⟨a20820, trivial⟩

theorem a20822 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0520.g20822 ⟨trivial, trivial, trivial, trivial⟩

theorem a20823 : GoodAt (mkPar 10 4) tab10 [3, 3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20823 ⟨a20822, trivial⟩

theorem a20824 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0520.g20824 ⟨a20823, a20821, a20815, a20813, trivial⟩

theorem a20825 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0520.g20825 ⟨a20824, a20807, a20782, a20776, trivial⟩

theorem a20826 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0520.g20826 ⟨a20825, a20757, a20689, trivial⟩

theorem a20827 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20827 ⟨a20826, trivial⟩

theorem a20828 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0520.g20828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20829 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0520.g20829 ⟨a20828, trivial, trivial⟩

theorem a20830 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0520.g20830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20831 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0520.g20831 ⟨trivial, trivial, trivial, trivial, a20830, trivial⟩

theorem a20832 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20832 ⟨a20831, trivial⟩

theorem a20833 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0520.g20833 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20834 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0520.g20834 ⟨a20833, trivial⟩

theorem a20835 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0520.g20835 ⟨trivial, a20834, trivial⟩

theorem a20836 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0520.g20836 ⟨trivial, a20835, trivial, trivial, trivial, a20832, trivial⟩

theorem a20837 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0520.g20837 ⟨a20836, a20829, trivial, trivial⟩

theorem a20838 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0520.g20838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20839 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0520.g20839 ⟨trivial, trivial, trivial, trivial, a20838, trivial⟩

theorem a20840 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0521.g20840 ⟨a20839, trivial, a20837, trivial⟩

theorem a20841 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0521.g20841 ⟨trivial, trivial, trivial, trivial⟩

theorem a20842 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20842 ⟨trivial, a20841, trivial⟩

theorem a20843 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0521.g20843 ⟨trivial, a20842, trivial, trivial⟩

theorem a20844 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0521.g20844 ⟨trivial, trivial, a20843, trivial⟩

theorem a20845 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20846 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0521.g20846 ⟨a20845, trivial, trivial, trivial, trivial⟩

theorem a20847 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20848 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0521.g20848 ⟨a20847, a20846, trivial⟩

theorem a20849 : GoodAt (mkPar 10 4) tab10 [1, 4, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20849 ⟨trivial, a20848, trivial⟩

theorem a20850 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0521.g20850 ⟨trivial, a20849, trivial, trivial⟩

theorem a20851 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0521.g20851 ⟨trivial, trivial, trivial, trivial⟩

theorem a20852 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20853 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0521.g20853 ⟨a20852, trivial, trivial, trivial, trivial⟩

theorem a20854 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20855 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0521.g20855 ⟨a20854, trivial, trivial, trivial, a20853, trivial⟩

theorem a20856 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20857 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0521.g20857 ⟨a20856, trivial, a20855, trivial⟩

theorem a20858 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20858 ⟨trivial, a20857, trivial⟩

theorem a20859 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0521.g20859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20860 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0521.g20860 ⟨trivial, trivial, trivial, trivial, trivial, a20859, trivial⟩

theorem a20861 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0521.g20861 ⟨trivial, trivial, a20860, trivial⟩

theorem a20862 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20863 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0521.g20863 ⟨trivial, trivial, trivial, a20862, trivial⟩

theorem a20864 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20864 ⟨trivial, a20863, trivial⟩

theorem a20865 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0521.g20865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20866 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0521.g20866 ⟨a20865, a20864, trivial, trivial, trivial, trivial, a20861, trivial⟩

theorem a20867 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0521.g20867 ⟨a20866, a20858, a20851, trivial, trivial⟩

theorem a20868 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0521.g20868 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20869 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0521.g20869 ⟨trivial, trivial, a20868, trivial⟩

theorem a20870 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20870 ⟨trivial, a20869, trivial⟩

theorem a20871 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0521.g20871 ⟨trivial, a20870, trivial, trivial, trivial, trivial⟩

theorem a20872 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0521.g20872 ⟨trivial, trivial, trivial⟩

theorem a20873 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0521.g20873 ⟨trivial, a20872, trivial, trivial, trivial, a20871, trivial⟩

theorem a20874 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0521.g20874 ⟨a20873, a20867, trivial⟩

theorem a20875 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20875 ⟨trivial, a20874, trivial⟩

theorem a20876 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0521.g20876 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20877 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0521.g20877 ⟨a20876, trivial⟩

theorem a20878 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0521.g20878 ⟨trivial, a20877, trivial⟩

theorem a20879 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0521.g20879 ⟨trivial, a20878, trivial, trivial, trivial⟩

theorem a20880 : GoodAt (mkPar 10 4) tab10 [0, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0522.g20880 ⟨trivial, trivial, trivial, a20879, trivial⟩

theorem a20881 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0522.g20881 ⟨trivial, trivial, trivial, trivial⟩

theorem a20882 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20882 ⟨trivial, a20881, trivial⟩

theorem a20883 : GoodAt (mkPar 10 4) tab10 [4, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0522.g20883 ⟨trivial, a20882, trivial, trivial⟩

theorem a20884 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0522.g20884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20885 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0522.g20885 ⟨trivial, trivial, a20884, trivial⟩

theorem a20886 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20886 ⟨trivial, a20885, trivial⟩

theorem a20887 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0522.g20887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20888 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0522.g20888 ⟨a20887, a20886, trivial, trivial, trivial, trivial⟩

theorem a20889 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0522.g20889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20890 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20890 ⟨trivial, a20889, trivial⟩

theorem a20891 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0522.g20891 ⟨trivial, a20890, a20888, trivial⟩

theorem a20892 : GoodAt (mkPar 10 4) tab10 [6, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20892 ⟨trivial, a20891, trivial⟩

theorem a20893 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0522.g20893 ⟨trivial, trivial, trivial, trivial⟩

theorem a20894 : GoodAt (mkPar 10 4) tab10 [6, 7, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0522.g20894 ⟨a20893, trivial⟩

theorem a20895 : GoodAt (mkPar 10 4) tab10 [7, 6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block0522.g20895 ⟨a20894, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20896 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0522.g20896 ⟨a20895, a20892, trivial, a20883, trivial, trivial, trivial, a20880, trivial⟩

theorem a20897 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0522.g20897 ⟨a20896, a20875, a20850, a20844, trivial, trivial, a20840, trivial⟩

theorem a20898 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0522.g20898 ⟨a20897, trivial, trivial⟩

theorem a20899 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0522.g20899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20900 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0522.g20900 ⟨a20899, trivial, trivial⟩

theorem a20901 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0522.g20901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20902 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0522.g20902 ⟨a20901, trivial, trivial, trivial⟩

theorem a20903 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0522.g20903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20904 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0522.g20904 ⟨a20903, trivial, trivial, a20902, trivial⟩

theorem a20905 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0522.g20905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20906 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0522.g20906 ⟨a20905, a20904, trivial⟩

theorem a20907 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0522.g20907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20908 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20908 ⟨trivial, a20907, trivial⟩

theorem a20909 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20909 ⟨trivial, a20908, trivial⟩

theorem a20910 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0522.g20910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20911 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0522.g20911 ⟨trivial, trivial, a20910, trivial⟩

theorem a20912 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0522.g20912 ⟨trivial, trivial, trivial, trivial, trivial, a20911, trivial⟩

theorem a20913 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0522.g20913 ⟨a20912, a20909, trivial, trivial, trivial, a20906, trivial⟩

theorem a20914 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0522.g20914 ⟨a20913, a20900, trivial, trivial⟩

theorem a20915 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0522.g20915 ⟨trivial, trivial, trivial, trivial⟩

theorem a20916 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0522.g20916 ⟨trivial, trivial, trivial⟩

theorem a20917 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0522.g20917 ⟨trivial, trivial, trivial, a20916, trivial⟩

theorem a20918 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20918 ⟨trivial, a20917, trivial⟩

theorem a20919 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0522.g20919 ⟨trivial, a20918, trivial⟩

theorem a20920 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0523.g20920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20921 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0523.g20921 ⟨trivial, trivial, a20920, trivial⟩

theorem a20922 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0523.g20922 ⟨trivial, trivial, trivial, trivial⟩

theorem a20923 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20923 ⟨trivial, a20922, trivial⟩

theorem a20924 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0523.g20924 ⟨trivial, a20923, trivial, trivial, trivial, trivial, trivial, a20921, trivial⟩

theorem a20925 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0523.g20925 ⟨a20924, a20919, a20915, trivial, trivial⟩

theorem a20926 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0523.g20926 ⟨trivial, trivial, trivial⟩

theorem a20927 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20927 ⟨trivial, a20926, trivial⟩

theorem a20928 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0523.g20928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20929 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0523.g20929 ⟨a20928, a20927, trivial, trivial, trivial⟩

theorem a20930 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20930 ⟨trivial, a20929, trivial⟩

theorem a20931 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0523.g20931 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20932 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0523.g20932 ⟨trivial, trivial, a20931, trivial⟩

theorem a20933 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20933 ⟨trivial, a20932, trivial⟩

theorem a20934 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0523.g20934 ⟨trivial, a20933, trivial, trivial, trivial, trivial⟩

theorem a20935 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0523.g20935 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20936 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20936 ⟨trivial, a20935, trivial⟩

theorem a20937 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0523.g20937 ⟨trivial, a20936, trivial, trivial, trivial, trivial, a20934, trivial⟩

theorem a20938 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0523.g20938 ⟨a20937, a20930, trivial, trivial, trivial, a20925, trivial⟩

theorem a20939 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0523.g20939 ⟨a20938, a20914, trivial⟩

theorem a20940 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0523.g20940 ⟨trivial, trivial, trivial⟩

theorem a20941 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20941 ⟨trivial, a20940, trivial⟩

theorem a20942 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0523.g20942 ⟨a20941, a20939, trivial⟩

theorem a20943 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0523.g20943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20944 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0523.g20944 ⟨a20943, trivial⟩

theorem a20945 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0523.g20945 ⟨trivial, trivial, trivial, trivial, trivial, a20944, trivial⟩

theorem a20946 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0523.g20946 ⟨a20945, trivial, trivial, trivial⟩

theorem a20947 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0523.g20947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20948 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0523.g20948 ⟨trivial, trivial, trivial⟩

theorem a20949 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0523.g20949 ⟨trivial, a20948, trivial, trivial, trivial, a20947, trivial⟩

theorem a20950 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0523.g20950 ⟨a20949, trivial, a20946, trivial⟩

theorem a20951 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0523.g20951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20952 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20952 ⟨trivial, a20951, trivial⟩

theorem a20953 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20953 ⟨trivial, a20952, trivial⟩

theorem a20954 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0523.g20954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20955 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20955 ⟨trivial, a20954, trivial⟩

theorem a20956 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0523.g20956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20955, trivial⟩

theorem a20957 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0523.g20957 ⟨a20956, a20953, trivial, trivial, trivial⟩

theorem a20958 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0523.g20958 ⟨trivial, trivial, trivial⟩

theorem a20959 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0523.g20959 ⟨trivial, a20958, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
