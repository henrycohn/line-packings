module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0620
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0621
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0622
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0623
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0154

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a24800 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0620.g24800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24801 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0620.g24801 ⟨a24800, trivial, trivial, trivial⟩

theorem a24802 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24802 ⟨trivial, a24801, trivial⟩

theorem a24803 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24803 ⟨trivial, trivial, trivial, trivial⟩

theorem a24804 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0620.g24804 ⟨a24803, a24802, trivial⟩

theorem a24805 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24805 ⟨trivial, a24804, trivial⟩

theorem a24806 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0620.g24806 ⟨trivial, trivial, trivial⟩

theorem a24807 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24807 ⟨trivial, a24806, trivial⟩

theorem a24808 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24808 ⟨trivial, trivial, trivial, trivial⟩

theorem a24809 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24809 ⟨trivial, a24808, trivial⟩

theorem a24810 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0620.g24810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24811 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0620.g24811 ⟨a24810, a24809, trivial, a24807, trivial⟩

theorem a24812 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0620.g24812 ⟨a24811, a24805, trivial, trivial⟩

theorem a24813 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0620.g24813 ⟨a24812, trivial⟩

theorem a24814 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0620.g24814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24815 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0620.g24815 ⟨a24814, trivial, trivial, trivial⟩

theorem a24816 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24816 ⟨trivial, a24815, trivial⟩

theorem a24817 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0620.g24817 ⟨trivial, trivial, trivial, trivial⟩

theorem a24818 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0620.g24818 ⟨a24817, a24816, trivial⟩

theorem a24819 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24819 ⟨trivial, a24818, trivial⟩

theorem a24820 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0620.g24820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24821 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24821 ⟨trivial, a24820, trivial⟩

theorem a24822 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24822 ⟨trivial, a24821, trivial⟩

theorem a24823 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0620.g24823 ⟨trivial, trivial, trivial⟩

theorem a24824 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0620.g24824 ⟨trivial, trivial, a24823, trivial⟩

theorem a24825 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24825 ⟨trivial, a24824, trivial⟩

theorem a24826 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0620.g24826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24827 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0620.g24827 ⟨a24826, a24825, trivial, trivial, trivial, a24822, trivial⟩

theorem a24828 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0620.g24828 ⟨a24827, a24819, trivial, trivial⟩

theorem a24829 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24829 ⟨trivial, a24828, trivial⟩

theorem a24830 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0620.g24830 ⟨trivial, trivial, trivial⟩

theorem a24831 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24831 ⟨trivial, a24830, trivial⟩

theorem a24832 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24832 ⟨trivial, a24831, trivial⟩

theorem a24833 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0620.g24833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24834 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0620.g24834 ⟨a24833, a24832, trivial, trivial⟩

theorem a24835 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0620.g24835 ⟨trivial, trivial, trivial⟩

theorem a24836 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24836 ⟨trivial, a24835, trivial⟩

theorem a24837 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0620.g24837 ⟨trivial, a24836, trivial⟩

theorem a24838 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0620.g24838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24839 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0620.g24839 ⟨a24838, a24837, trivial, trivial, trivial⟩

theorem a24840 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24840 ⟨trivial, a24839, trivial⟩

theorem a24841 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0621.g24841 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24842 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24842 ⟨trivial, a24841, trivial⟩

theorem a24843 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0621.g24843 ⟨trivial, a24842, trivial, trivial, trivial, trivial⟩

theorem a24844 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0621.g24844 ⟨a24843, a24840, trivial, trivial, a24834, trivial⟩

theorem a24845 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0621.g24845 ⟨a24844, a24829, trivial, trivial, trivial⟩

theorem a24846 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24846 ⟨a24845, a24813, trivial⟩

theorem a24847 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0621.g24847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24848 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0621.g24848 ⟨a24847, trivial, trivial⟩

theorem a24849 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24849 ⟨trivial, trivial, trivial, trivial⟩

theorem a24850 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0621.g24850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24851 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0621.g24851 ⟨a24850, trivial, trivial, trivial⟩

theorem a24852 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24852 ⟨trivial, a24851, trivial⟩

theorem a24853 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0621.g24853 ⟨trivial, a24852, trivial, trivial, trivial⟩

theorem a24854 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24854 ⟨trivial, a24853, trivial⟩

theorem a24855 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0621.g24855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24856 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0621.g24856 ⟨a24855, a24854, trivial, trivial, trivial, a24849, trivial⟩

theorem a24857 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0621.g24857 ⟨a24856, trivial, a24848, trivial⟩

theorem a24858 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24858 ⟨a24857, a24846, trivial⟩

theorem a24859 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0621.g24859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24860 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0621.g24860 ⟨a24859, trivial, trivial⟩

theorem a24861 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24861 ⟨trivial, a24860, trivial⟩

theorem a24862 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0621.g24862 ⟨a24861, trivial⟩

theorem a24863 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24863 ⟨a24862, a24858, trivial⟩

theorem a24864 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24864 ⟨trivial, trivial, trivial, trivial⟩

theorem a24865 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0621.g24865 ⟨a24864, trivial⟩

theorem a24866 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24866 ⟨trivial, trivial, trivial, trivial⟩

theorem a24867 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24867 ⟨trivial, a24866, trivial⟩

theorem a24868 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0621.g24868 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24869 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0621.g24869 ⟨a24868, a24867, trivial, trivial, trivial⟩

theorem a24870 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24870 ⟨a24869, a24865, trivial⟩

theorem a24871 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24871 ⟨trivial, a24870, trivial⟩

theorem a24872 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0621.g24872 ⟨trivial, trivial, trivial, trivial⟩

theorem a24873 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24873 ⟨trivial, a24872, trivial⟩

theorem a24874 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0621.g24874 ⟨trivial, a24873, trivial, trivial, trivial⟩

theorem a24875 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0621.g24875 ⟨a24874, trivial, trivial⟩

theorem a24876 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0621.g24876 ⟨trivial, a24875, trivial⟩

theorem a24877 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0621.g24877 ⟨a24876, trivial⟩

theorem a24878 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0621.g24878 ⟨trivial, a24877, a24871, trivial⟩

theorem a24879 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0621.g24879 ⟨a24878, a24863, trivial⟩

theorem a24880 : GoodAt (mkPar 11 4) tab11 [3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0622.g24880 ⟨a24879, a24799, trivial⟩

theorem a24881 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24882 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0622.g24882 ⟨a24881, trivial, trivial, trivial⟩

theorem a24883 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0622.g24883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24884 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0622.g24884 ⟨a24883, trivial, a24882, trivial⟩

theorem a24885 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0622.g24885 ⟨a24884, trivial⟩

theorem a24886 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0622.g24886 ⟨a24885, trivial⟩

theorem a24887 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24888 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0622.g24888 ⟨a24887, trivial, trivial⟩

theorem a24889 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0622.g24889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24890 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0622.g24890 ⟨a24889, trivial, trivial⟩

theorem a24891 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24891 ⟨trivial, a24890, trivial⟩

theorem a24892 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24892 ⟨trivial, trivial, trivial, trivial⟩

theorem a24893 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0622.g24893 ⟨trivial, trivial, trivial⟩

theorem a24894 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0622.g24894 ⟨trivial, a24893, trivial, trivial, a24892, trivial⟩

theorem a24895 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0622.g24895 ⟨a24894, a24891, trivial, trivial⟩

theorem a24896 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0622.g24896 ⟨a24895, trivial⟩

theorem a24897 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0622.g24897 ⟨trivial, a24896, a24888, trivial⟩

theorem a24898 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0622.g24898 ⟨a24897, a24886, trivial⟩

theorem a24899 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0622.g24899 ⟨trivial, trivial, trivial⟩

theorem a24900 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0622.g24900 ⟨a24899, trivial, trivial⟩

theorem a24901 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0622.g24901 ⟨trivial, trivial, trivial⟩

theorem a24902 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24902 ⟨trivial, a24901, trivial⟩

theorem a24903 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0622.g24903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24904 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0622.g24904 ⟨a24903, trivial, trivial⟩

theorem a24905 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24905 ⟨trivial, a24904, trivial⟩

theorem a24906 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24906 ⟨trivial, a24905, trivial⟩

theorem a24907 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24907 ⟨trivial, trivial, trivial, trivial⟩

theorem a24908 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24908 ⟨trivial, a24907, trivial⟩

theorem a24909 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24909 ⟨trivial, a24908, trivial⟩

theorem a24910 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24910 ⟨trivial, a24909, trivial⟩

theorem a24911 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24911 ⟨trivial, trivial, trivial, trivial⟩

theorem a24912 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24912 ⟨trivial, a24911, trivial⟩

theorem a24913 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24913 ⟨trivial, a24912, trivial⟩

theorem a24914 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0622.g24914 ⟨trivial, trivial, trivial, a24913, trivial⟩

theorem a24915 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0622.g24915 ⟨a24914, a24910, trivial, a24906, trivial⟩

theorem a24916 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0622.g24916 ⟨a24915, a24902, a24900, trivial⟩

theorem a24917 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0622.g24917 ⟨trivial, trivial, trivial, trivial⟩

theorem a24918 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0622.g24918 ⟨trivial, a24917, trivial⟩

theorem a24919 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0622.g24919 ⟨trivial, a24918, trivial, trivial⟩

theorem a24920 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0623.g24920 ⟨trivial, trivial, trivial⟩

theorem a24921 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24921 ⟨trivial, trivial, trivial, trivial⟩

theorem a24922 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0623.g24922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24923 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24923 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24924 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0623.g24924 ⟨a24923, trivial, trivial, a24922, trivial⟩

theorem a24925 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0623.g24925 ⟨a24924, a24921, trivial⟩

theorem a24926 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0623.g24926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24927 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0623.g24927 ⟨a24926, trivial, trivial, trivial⟩

theorem a24928 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24928 ⟨trivial, a24927, trivial⟩

theorem a24929 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24930 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0623.g24930 ⟨a24929, trivial, trivial, trivial, trivial⟩

theorem a24931 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0623.g24931 ⟨trivial, trivial, trivial⟩

theorem a24932 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24932 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24933 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0623.g24933 ⟨a24932, a24931, trivial, trivial, a24930, trivial⟩

theorem a24934 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0623.g24934 ⟨a24933, a24928, trivial, trivial, a24925, trivial⟩

theorem a24935 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24935 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24936 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0623.g24936 ⟨a24935, trivial, trivial, trivial, trivial, trivial⟩

theorem a24937 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0623.g24937 ⟨a24936, trivial, trivial, trivial⟩

theorem a24938 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24938 ⟨trivial, a24937, trivial⟩

theorem a24939 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0623.g24939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24940 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24940 ⟨trivial, a24939, trivial⟩

theorem a24941 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24941 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24942 : GoodAt (mkPar 11 4) tab11 [5, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0623.g24942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24941, trivial⟩

theorem a24943 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0623.g24943 ⟨a24942, a24940, trivial, trivial, trivial, trivial, trivial⟩

theorem a24944 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0623.g24944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24945 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0623.g24945 ⟨a24944, trivial, trivial, trivial, trivial, trivial⟩

theorem a24946 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24946 ⟨trivial, a24945, trivial⟩

theorem a24947 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0623.g24947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24948 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0623.g24948 ⟨trivial, trivial, trivial⟩

theorem a24949 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0623.g24949 ⟨trivial, a24948, trivial, trivial, trivial, a24947, trivial⟩

theorem a24950 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0623.g24950 ⟨a24949, a24946, trivial, trivial, trivial, a24943, trivial⟩

theorem a24951 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0623.g24951 ⟨a24950, a24938, a24934, trivial⟩

theorem a24952 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24952 ⟨trivial, trivial, trivial, trivial⟩

theorem a24953 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24953 ⟨trivial, a24952, trivial⟩

theorem a24954 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0623.g24954 ⟨a24953, a24951, trivial⟩

theorem a24955 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24955 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24956 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0623.g24956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24957 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0623.g24957 ⟨a24956, a24955, trivial⟩

theorem a24958 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0623.g24958 ⟨trivial, trivial, trivial, trivial⟩

theorem a24959 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0623.g24959 ⟨trivial, a24958, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
