module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0620
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0621
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0622
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0623
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0151
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0152
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0153
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0154

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a24800 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0620.g24800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24801 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0620.g24801 ⟨a24800, trivial, trivial, trivial⟩

theorem a24802 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24802 ⟨trivial, a24801, trivial⟩

theorem a24803 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0620.g24803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24804 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0620.g24804 ⟨a24803, a24802, a24799, a24796, trivial, trivial⟩

theorem a24805 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24805 ⟨trivial, a24804, trivial⟩

theorem a24806 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0620.g24806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24807 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0620.g24807 ⟨a24806, a24805, a24795, trivial, a24793, trivial⟩

theorem a24808 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24808 ⟨trivial, a24807, trivial⟩

theorem a24809 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0620.g24809 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24810 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0620.g24810 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24811 : GoodAt (mkPar 10 4) tab10 [6, 7, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0620.g24811 ⟨a24810, trivial⟩

theorem a24812 : GoodAt (mkPar 10 4) tab10 [7, 6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0620.g24812 ⟨a24811, trivial, trivial, trivial, trivial, trivial, a24809, trivial⟩

theorem a24813 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0620.g24813 ⟨a24812, a24808, a24787, a24782, trivial, trivial, trivial, a24777, trivial⟩

theorem a24814 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0620.g24814 ⟨a24813, a24762, a24682, a24662, trivial, trivial, a24654, trivial⟩

theorem a24815 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0620.g24815 ⟨a24814, a24594, a24334, a24304, trivial⟩

theorem a24816 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0620.g24816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24817 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0620.g24817 ⟨a24816, trivial, trivial⟩

theorem a24818 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0620.g24818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24819 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0620.g24819 ⟨a24818, trivial, trivial, trivial⟩

theorem a24820 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24820 ⟨trivial, a24819, trivial⟩

theorem a24821 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0620.g24821 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24822 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0620.g24822 ⟨a24821, a24820, a24817, trivial⟩

theorem a24823 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24823 ⟨trivial, trivial, trivial, trivial⟩

theorem a24824 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0620.g24824 ⟨trivial, trivial, trivial⟩

theorem a24825 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24825 ⟨trivial, trivial, trivial, trivial⟩

theorem a24826 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24826 ⟨trivial, a24825, trivial⟩

theorem a24827 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0620.g24827 ⟨trivial, a24826, trivial, trivial⟩

theorem a24828 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24828 ⟨trivial, trivial, trivial, trivial⟩

theorem a24829 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24829 ⟨trivial, trivial, trivial, trivial⟩

theorem a24830 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block0620.g24830 ⟨trivial, trivial, a24829, trivial, trivial, a24828, trivial⟩

theorem a24831 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0620.g24831 ⟨a24830, a24827, a24824, trivial⟩

theorem a24832 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24832 ⟨trivial, trivial, trivial, trivial⟩

theorem a24833 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24833 ⟨trivial, a24832, trivial⟩

theorem a24834 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0620.g24834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24835 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0620.g24835 ⟨trivial, trivial, trivial, trivial, trivial, a24834, trivial⟩

theorem a24836 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0620.g24836 ⟨a24835, a24833, a24831, trivial⟩

theorem a24837 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24837 ⟨trivial, a24836, trivial⟩

theorem a24838 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24838 ⟨trivial, trivial, trivial, trivial⟩

theorem a24839 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0620.g24839 ⟨trivial, trivial, trivial, a24838, trivial⟩

theorem a24840 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0621.g24840 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24841 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0621.g24841 ⟨trivial, trivial, trivial, a24840, trivial⟩

theorem a24842 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24842 ⟨trivial, a24841, trivial⟩

theorem a24843 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0621.g24843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24844 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0621.g24844 ⟨a24843, a24842, trivial, trivial, trivial, trivial, a24839, trivial⟩

theorem a24845 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0621.g24845 ⟨a24844, a24837, a24823, a24822, trivial⟩

theorem a24846 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0621.g24846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24847 : GoodAt (mkPar 10 4) tab10 [1, 1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0621.g24847 ⟨a24846, trivial⟩

theorem a24848 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24848 ⟨a24847, a24845, trivial⟩

theorem a24849 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24849 ⟨a24848, a24815, trivial⟩

theorem a24850 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24850 ⟨trivial, trivial, trivial, trivial⟩

theorem a24851 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0621.g24851 ⟨a24850, trivial, trivial⟩

theorem a24852 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0621.g24852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24853 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24853 ⟨trivial, trivial, trivial, trivial⟩

theorem a24854 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0621.g24854 ⟨trivial, trivial, trivial⟩

theorem a24855 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0621.g24855 ⟨trivial, a24854, trivial, trivial, trivial, trivial, trivial⟩

theorem a24856 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0621.g24856 ⟨trivial, trivial, a24855, trivial⟩

theorem a24857 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24857 ⟨trivial, a24856, trivial⟩

theorem a24858 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0621.g24858 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24859 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0621.g24859 ⟨a24858, a24857, a24853, a24852, trivial⟩

theorem a24860 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24860 ⟨a24859, a24851, trivial⟩

theorem a24861 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0621.g24861 ⟨trivial, trivial, trivial⟩

theorem a24862 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0621.g24862 ⟨trivial, trivial, trivial⟩

theorem a24863 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24863 ⟨trivial, a24862, trivial⟩

theorem a24864 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0621.g24864 ⟨trivial, trivial, a24863, trivial⟩

theorem a24865 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0621.g24865 ⟨trivial, trivial, trivial⟩

theorem a24866 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24866 ⟨trivial, a24865, trivial⟩

theorem a24867 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24867 ⟨trivial, a24866, trivial⟩

theorem a24868 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block0621.g24868 ⟨trivial, a24867, a24864, a24861, trivial⟩

theorem a24869 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0621.g24869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24870 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0621.g24870 ⟨a24869, trivial, trivial, trivial⟩

theorem a24871 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0621.g24871 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24872 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24872 ⟨a24871, a24870, trivial⟩

theorem a24873 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24873 ⟨trivial, trivial, trivial, trivial⟩

theorem a24874 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24874 ⟨trivial, trivial, trivial, trivial⟩

theorem a24875 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block0621.g24875 ⟨trivial, trivial, a24874, trivial, trivial, a24873, trivial⟩

theorem a24876 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24876 ⟨a24875, a24872, trivial⟩

theorem a24877 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24877 ⟨trivial, trivial, trivial, trivial⟩

theorem a24878 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24878 ⟨trivial, a24877, trivial⟩

theorem a24879 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0621.g24879 ⟨a24878, trivial⟩

theorem a24880 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24880 ⟨trivial, trivial, trivial, trivial⟩

theorem a24881 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24881 ⟨trivial, trivial, trivial, trivial⟩

theorem a24882 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24882 ⟨trivial, a24881, trivial⟩

theorem a24883 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0622.g24883 ⟨trivial, a24882, a24880, trivial⟩

theorem a24884 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0622.g24884 ⟨a24883, a24879, a24876, trivial⟩

theorem a24885 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24886 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24886 ⟨trivial, trivial, trivial, trivial⟩

theorem a24887 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0622.g24887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24888 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0622.g24888 ⟨a24887, trivial, trivial, trivial, trivial⟩

theorem a24889 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24889 ⟨trivial, a24888, trivial⟩

theorem a24890 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24890 ⟨trivial, a24889, trivial⟩

theorem a24891 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24891 ⟨trivial, trivial, trivial, trivial⟩

theorem a24892 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24893 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24893 ⟨trivial, a24892, trivial⟩

theorem a24894 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0622.g24894 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24895 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0622.g24895 ⟨a24894, a24893, a24891, trivial, trivial, trivial⟩

theorem a24896 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0622.g24896 ⟨a24895, a24890, a24886, a24885, trivial⟩

theorem a24897 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24898 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0622.g24898 ⟨trivial, trivial, a24897, trivial⟩

theorem a24899 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0622.g24899 ⟨trivial, a24898, trivial, trivial⟩

theorem a24900 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0622.g24900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24901 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24902 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0622.g24902 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24903 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0622.g24903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24904 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24904 ⟨trivial, a24903, trivial⟩

theorem a24905 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0622.g24905 ⟨trivial, a24904, a24902, trivial⟩

theorem a24906 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0622.g24906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24907 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0622.g24907 ⟨a24906, a24905, a24901, trivial, trivial, a24900, trivial⟩

theorem a24908 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0622.g24908 ⟨a24907, a24899, a24896, trivial⟩

theorem a24909 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0622.g24909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24910 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0622.g24910 ⟨a24909, trivial, trivial, trivial, trivial⟩

theorem a24911 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24912 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24912 ⟨trivial, a24911, trivial⟩

theorem a24913 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24913 ⟨trivial, a24912, trivial⟩

theorem a24914 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0622.g24914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24915 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0622.g24915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24914, trivial⟩

theorem a24916 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0622.g24916 ⟨a24915, a24913, a24910, trivial⟩

theorem a24917 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24918 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24918 ⟨trivial, a24917, trivial⟩

theorem a24919 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0622.g24919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24920 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0623.g24920 ⟨a24919, a24918, trivial, trivial, trivial, trivial⟩

theorem a24921 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0623.g24921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24922 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24922 ⟨trivial, a24921, trivial⟩

theorem a24923 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24923 ⟨trivial, a24922, trivial⟩

theorem a24924 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24925 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24926 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24926 ⟨trivial, a24925, trivial⟩

theorem a24927 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0623.g24927 ⟨trivial, a24926, trivial, trivial, trivial, trivial, a24924, trivial⟩

theorem a24928 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0623.g24928 ⟨a24927, a24923, a24920, trivial⟩

theorem a24929 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24929 ⟨trivial, a24928, trivial⟩

theorem a24930 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24930 ⟨trivial, trivial, trivial, trivial⟩

theorem a24931 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0623.g24931 ⟨a24930, a24929, a24916, trivial⟩

theorem a24932 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0623.g24932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24933 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0623.g24933 ⟨a24932, trivial, trivial, trivial, trivial, trivial⟩

theorem a24934 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24935 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24935 ⟨trivial, a24934, trivial⟩

theorem a24936 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0623.g24936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24937 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0623.g24937 ⟨a24936, a24935, trivial, a24933, trivial⟩

theorem a24938 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24938 ⟨trivial, trivial, trivial, trivial⟩

theorem a24939 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block0623.g24939 ⟨trivial, trivial, a24938, trivial, trivial⟩

theorem a24940 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0623.g24940 ⟨trivial, trivial, trivial⟩

theorem a24941 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0623.g24941 ⟨trivial, a24940, trivial, trivial, trivial⟩

theorem a24942 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24943 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24944 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24944 ⟨trivial, a24943, trivial⟩

theorem a24945 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0623.g24945 ⟨trivial, a24944, trivial, a24942, trivial⟩

theorem a24946 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24946 ⟨trivial, a24945, trivial⟩

theorem a24947 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0623.g24947 ⟨trivial, a24946, a24941, trivial⟩

theorem a24948 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24949 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0623.g24949 ⟨trivial, trivial, a24948, trivial⟩

theorem a24950 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24950 ⟨trivial, a24949, trivial⟩

theorem a24951 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0623.g24951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24952 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0623.g24952 ⟨trivial, trivial, trivial⟩

theorem a24953 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0623.g24953 ⟨trivial, a24952, trivial, trivial, trivial, trivial, a24951, trivial⟩

theorem a24954 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0623.g24954 ⟨a24953, a24950, a24947, a24939, trivial, trivial, a24937, trivial⟩

theorem a24955 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0623.g24955 ⟨a24954, a24931, a24908, trivial⟩

theorem a24956 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24956 ⟨trivial, trivial, trivial, trivial⟩

theorem a24957 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24957 ⟨trivial, trivial, trivial, trivial⟩

theorem a24958 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0623.g24958 ⟨trivial, a24957, a24956, trivial⟩

theorem a24959 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 0, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24959 ⟨trivial, a24958, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
