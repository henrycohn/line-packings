module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0220
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0221
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0222
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0223
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0054

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a8800 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8800 ⟨trivial, a8799, trivial⟩

theorem a8801 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0220.g8801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8802 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0220.g8802 ⟨a8801, a8800, trivial, trivial⟩

theorem a8803 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8803 ⟨trivial, a8802, trivial⟩

theorem a8804 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8804 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8805 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8805 ⟨trivial, trivial, trivial, trivial⟩

theorem a8806 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8806 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8807 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8807 ⟨trivial, a8806, trivial⟩

theorem a8808 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0220.g8808 ⟨trivial, a8807, a8805, trivial, trivial, a8804, trivial⟩

theorem a8809 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0220.g8809 ⟨a8808, a8803, a8797, trivial⟩

theorem a8810 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8810 ⟨trivial, trivial, trivial, trivial⟩

theorem a8811 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8811 ⟨trivial, a8810, trivial⟩

theorem a8812 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0220.g8812 ⟨a8811, a8809, trivial⟩

theorem a8813 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8813 ⟨trivial, trivial, trivial, trivial⟩

theorem a8814 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0220.g8814 ⟨trivial, trivial, trivial, a8813, trivial⟩

theorem a8815 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8815 ⟨trivial, trivial, trivial, trivial⟩

theorem a8816 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8817 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8817 ⟨trivial, a8816, trivial⟩

theorem a8818 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0220.g8818 ⟨trivial, a8817, trivial, trivial, trivial⟩

theorem a8819 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8820 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8820 ⟨trivial, a8819, trivial⟩

theorem a8821 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0220.g8821 ⟨trivial, a8820, trivial, a8818, trivial⟩

theorem a8822 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8822 ⟨trivial, a8821, trivial⟩

theorem a8823 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0220.g8823 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8824 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0220.g8824 ⟨a8823, a8822, a8815, trivial, trivial, trivial, a8814, trivial⟩

theorem a8825 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0220.g8825 ⟨a8824, a8812, a8783, a8779, trivial⟩

theorem a8826 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8826 ⟨trivial, trivial, trivial, trivial⟩

theorem a8827 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8827 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8828 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8828 ⟨trivial, a8827, trivial⟩

theorem a8829 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0220.g8829 ⟨trivial, a8828, trivial, trivial, trivial, trivial⟩

theorem a8830 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0220.g8830 ⟨a8829, trivial, a8826, trivial⟩

theorem a8831 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8831 ⟨trivial, trivial, trivial, trivial⟩

theorem a8832 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0220.g8832 ⟨trivial, trivial, a8831, trivial⟩

theorem a8833 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8833 ⟨trivial, trivial, trivial, trivial⟩

theorem a8834 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8835 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0220.g8835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8836 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0220.g8836 ⟨trivial, a8835, trivial⟩

theorem a8837 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0220.g8837 ⟨trivial, a8836, a8834, trivial⟩

theorem a8838 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0220.g8838 ⟨trivial, trivial, trivial, trivial⟩

theorem a8839 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block0220.g8839 ⟨trivial, trivial, a8838, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8840 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0221.g8840 ⟨a8839, a8837, a8833, trivial, trivial⟩

theorem a8841 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8841 ⟨trivial, a8840, trivial⟩

theorem a8842 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0221.g8842 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8843 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0221.g8843 ⟨trivial, trivial, trivial⟩

theorem a8844 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0221.g8844 ⟨trivial, a8843, trivial, trivial, trivial, trivial⟩

theorem a8845 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8845 ⟨trivial, a8844, trivial⟩

theorem a8846 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0221.g8846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8847 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0221.g8847 ⟨a8846, a8845, trivial, trivial, trivial, a8842, trivial⟩

theorem a8848 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0221.g8848 ⟨a8847, a8841, a8832, a8830, trivial⟩

theorem a8849 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0221.g8849 ⟨trivial, trivial, trivial, trivial⟩

theorem a8850 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0221.g8850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8851 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0221.g8851 ⟨a8850, trivial, a8849, trivial⟩

theorem a8852 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0221.g8852 ⟨trivial, trivial, trivial, trivial⟩

theorem a8853 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0221.g8853 ⟨a8852, trivial, a8851, trivial⟩

theorem a8854 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0221.g8854 ⟨trivial, trivial, trivial, trivial⟩

theorem a8855 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0221.g8855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8856 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0221.g8856 ⟨a8855, trivial, trivial, trivial, trivial⟩

theorem a8857 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8857 ⟨trivial, a8856, trivial⟩

theorem a8858 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0221.g8858 ⟨trivial, a8857, trivial, trivial⟩

theorem a8859 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0221.g8859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8860 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0221.g8860 ⟨trivial, trivial, trivial, trivial⟩

theorem a8861 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0221.g8861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8862 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8862 ⟨trivial, a8861, trivial⟩

theorem a8863 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0221.g8863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8864 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0221.g8864 ⟨a8863, a8862, a8860, trivial, trivial, trivial, a8859, trivial⟩

theorem a8865 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0221.g8865 ⟨a8864, a8858, a8854, trivial, trivial⟩

theorem a8866 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0221.g8866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8867 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0221.g8867 ⟨a8866, trivial, trivial, trivial, trivial⟩

theorem a8868 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0221.g8868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8869 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8869 ⟨trivial, a8868, trivial⟩

theorem a8870 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0221.g8870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8871 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0221.g8871 ⟨a8870, a8869, trivial, trivial, trivial⟩

theorem a8872 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8872 ⟨trivial, a8871, trivial⟩

theorem a8873 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0221.g8873 ⟨trivial, a8872, a8867, trivial⟩

theorem a8874 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0221.g8874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8875 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0221.g8875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8876 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0221.g8876 ⟨trivial, a8875, trivial⟩

theorem a8877 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0221.g8877 ⟨trivial, a8876, a8874, trivial⟩

theorem a8878 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0221.g8878 ⟨trivial, trivial, trivial, trivial⟩

theorem a8879 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block0221.g8879 ⟨trivial, trivial, a8878, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8880 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0222.g8880 ⟨a8879, a8877, trivial, trivial, trivial⟩

theorem a8881 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8881 ⟨trivial, a8880, trivial⟩

theorem a8882 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8883 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8883 ⟨trivial, a8882, trivial⟩

theorem a8884 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0222.g8884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8885 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0222.g8885 ⟨a8884, a8883, trivial, trivial, trivial, trivial⟩

theorem a8886 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0222.g8886 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8887 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8887 ⟨trivial, a8886, trivial⟩

theorem a8888 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0222.g8888 ⟨trivial, a8887, trivial, trivial⟩

theorem a8889 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0222.g8889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8890 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8890 ⟨trivial, a8889, trivial⟩

theorem a8891 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0222.g8891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8892 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0222.g8892 ⟨a8891, a8890, a8888, trivial, trivial, trivial, a8885, trivial⟩

theorem a8893 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0222.g8893 ⟨a8892, a8881, a8873, a8865, trivial⟩

theorem a8894 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8895 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8895 ⟨trivial, a8894, trivial⟩

theorem a8896 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0222.g8896 ⟨a8895, a8893, trivial⟩

theorem a8897 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8898 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0222.g8898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8899 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8900 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8901 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8901 ⟨trivial, a8900, trivial⟩

theorem a8902 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0222.g8902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8903 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0222.g8903 ⟨a8902, a8901, a8899, a8898, a8897, trivial⟩

theorem a8904 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8905 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8905 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8906 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0222.g8906 ⟨trivial, trivial, a8905, trivial⟩

theorem a8907 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8908 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8908 ⟨trivial, a8907, trivial⟩

theorem a8909 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0222.g8909 ⟨trivial, a8908, trivial, trivial, trivial, trivial⟩

theorem a8910 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0222.g8910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8911 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0222.g8911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8912 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8912 ⟨trivial, a8911, trivial⟩

theorem a8913 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0222.g8913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8914 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block0222.g8914 ⟨a8913, a8912, trivial, a8910, a8909, trivial⟩

theorem a8915 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0222.g8915 ⟨trivial, a8914, trivial⟩

theorem a8916 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0222.g8916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8917 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0222.g8917 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8918 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0222.g8918 ⟨a8917, trivial⟩

theorem a8919 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block0222.g8919 ⟨a8918, trivial, trivial, trivial, trivial, trivial, a8916, trivial⟩

theorem a8920 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0223.g8920 ⟨a8919, a8915, a8906, a8904, trivial, trivial, a8903, trivial⟩

theorem a8921 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0223.g8921 ⟨a8920, a8896, a8853, a8848, trivial⟩

theorem a8922 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8923 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8924 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8924 ⟨trivial, a8923, trivial⟩

theorem a8925 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0223.g8925 ⟨trivial, a8924, trivial, a8922, trivial⟩

theorem a8926 : GoodAt (mkPar 10 4) tab10 [1, 3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0223.g8926 ⟨a8925, trivial⟩

theorem a8927 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0223.g8927 ⟨a8926, a8921, trivial⟩

theorem a8928 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0223.g8928 ⟨trivial, trivial, trivial, trivial⟩

theorem a8929 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8930 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8930 ⟨trivial, a8929, trivial⟩

theorem a8931 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0223.g8931 ⟨trivial, a8930, trivial, a8928, trivial⟩

theorem a8932 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0223.g8932 ⟨trivial, trivial, trivial, trivial⟩

theorem a8933 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0223.g8933 ⟨trivial, trivial, a8932, trivial⟩

theorem a8934 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0223.g8934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8935 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8935 ⟨trivial, a8934, trivial⟩

theorem a8936 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0223.g8936 ⟨trivial, a8935, trivial, trivial⟩

theorem a8937 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0223.g8937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8938 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0223.g8938 ⟨a8937, a8936, trivial, trivial, trivial⟩

theorem a8939 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8940 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8940 ⟨trivial, a8939, trivial⟩

theorem a8941 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0223.g8941 ⟨trivial, a8940, trivial, trivial⟩

theorem a8942 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8943 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8943 ⟨trivial, a8942, trivial⟩

theorem a8944 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block0223.g8944 ⟨trivial, a8943, a8941, a8938, trivial⟩

theorem a8945 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8945 ⟨trivial, a8944, trivial⟩

theorem a8946 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8947 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0223.g8947 ⟨a8946, trivial⟩

theorem a8948 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block0223.g8948 ⟨a8947, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8949 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0223.g8949 ⟨a8948, a8945, a8933, trivial, a8931, trivial⟩

theorem a8950 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8951 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0223.g8951 ⟨trivial, trivial, trivial, trivial⟩

theorem a8952 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0223.g8952 ⟨trivial, a8951, trivial, trivial, trivial, trivial⟩

theorem a8953 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0223.g8953 ⟨trivial, a8952, trivial⟩

theorem a8954 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0223.g8954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8955 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0223.g8955 ⟨a8954, a8953, trivial, trivial, a8950, trivial⟩

theorem a8956 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8957 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0223.g8957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8958 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0223.g8958 ⟨trivial, trivial, a8957, trivial⟩

theorem a8959 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 0, 3, 4, 4, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0223.g8959 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
