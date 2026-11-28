module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0220
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0221
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0222
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0223
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0054

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a8800 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0220.g8800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8801 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0220.g8801 ⟨a8800, trivial, trivial, trivial⟩

theorem a8802 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8802 ⟨trivial, a8801, trivial⟩

theorem a8803 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0220.g8803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8804 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0220.g8804 ⟨a8803, a8802, trivial, trivial, trivial⟩

theorem a8805 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8805 ⟨trivial, a8804, trivial⟩

theorem a8806 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0220.g8806 ⟨trivial, trivial, trivial⟩

theorem a8807 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0220.g8807 ⟨trivial, a8806, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8808 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0220.g8808 ⟨a8807, a8805, trivial, trivial, a8799, trivial⟩

theorem a8809 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0220.g8809 ⟨a8808, a8797, a8786, trivial⟩

theorem a8810 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0220.g8810 ⟨a8809, trivial⟩

theorem a8811 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0220.g8811 ⟨a8810, a8768, trivial⟩

theorem a8812 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0220.g8812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8813 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0220.g8813 ⟨a8812, trivial, trivial, trivial⟩

theorem a8814 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0220.g8814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8815 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0220.g8815 ⟨a8814, a8813, trivial⟩

theorem a8816 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0220.g8816 ⟨trivial, trivial, trivial, trivial⟩

theorem a8817 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0220.g8817 ⟨a8816, trivial, a8815, trivial⟩

theorem a8818 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0220.g8818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8819 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0220.g8819 ⟨a8818, trivial, trivial, trivial⟩

theorem a8820 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0220.g8820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8821 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0220.g8821 ⟨a8820, trivial, trivial, trivial, trivial⟩

theorem a8822 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0220.g8822 ⟨a8821, a8819, trivial⟩

theorem a8823 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8823 ⟨trivial, a8822, trivial⟩

theorem a8824 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0220.g8824 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8825 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0220.g8825 ⟨a8824, a8823, a8817, trivial⟩

theorem a8826 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0220.g8826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8827 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8827 ⟨trivial, a8826, trivial⟩

theorem a8828 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8828 ⟨trivial, a8827, trivial⟩

theorem a8829 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0220.g8829 ⟨a8828, trivial⟩

theorem a8830 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0220.g8830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8831 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0220.g8831 ⟨a8830, trivial, trivial⟩

theorem a8832 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8832 ⟨trivial, a8831, trivial⟩

theorem a8833 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0220.g8833 ⟨trivial, a8832, trivial⟩

theorem a8834 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0220.g8834 ⟨a8833, a8829, trivial⟩

theorem a8835 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0220.g8835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8836 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0220.g8836 ⟨trivial, trivial, trivial, a8835, trivial⟩

theorem a8837 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0220.g8837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8838 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0220.g8838 ⟨a8837, trivial, trivial, trivial⟩

theorem a8839 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0220.g8839 ⟨trivial, trivial, a8838, trivial⟩

theorem a8840 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0221.g8840 ⟨trivial, trivial, trivial⟩

theorem a8841 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0221.g8841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8842 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0221.g8842 ⟨a8841, a8840, trivial, trivial⟩

theorem a8843 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0221.g8843 ⟨trivial, a8842, trivial⟩

theorem a8844 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0221.g8844 ⟨trivial, a8843, a8839, trivial, trivial⟩

theorem a8845 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0221.g8845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8846 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0221.g8846 ⟨a8845, trivial, trivial, trivial, trivial⟩

theorem a8847 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8848 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0221.g8848 ⟨a8847, a8846, trivial⟩

theorem a8849 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0221.g8849 ⟨trivial, trivial, trivial, trivial⟩

theorem a8850 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0221.g8850 ⟨a8849, trivial, a8848, trivial⟩

theorem a8851 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8851 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8852 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8852 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8853 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0221.g8853 ⟨trivial, a8852, trivial⟩

theorem a8854 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0221.g8854 ⟨trivial, a8853, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8855 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 13 Block0221.g8855 ⟨a8854, trivial, trivial, a8851, trivial, trivial⟩

theorem a8856 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0221.g8856 ⟨trivial, trivial, trivial, trivial⟩

theorem a8857 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8857 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8858 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0221.g8858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8859 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0221.g8859 ⟨a8858, trivial, trivial, trivial, trivial, a8857, trivial⟩

theorem a8860 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0221.g8860 ⟨a8859, a8856, a8855, trivial⟩

theorem a8861 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0221.g8861 ⟨trivial, a8860, trivial⟩

theorem a8862 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8862 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8863 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0221.g8863 ⟨trivial, trivial, a8862, trivial⟩

theorem a8864 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0221.g8864 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8865 : GoodAt (mkPar 11 4) tab11 [2, 2, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0221.g8865 ⟨a8864, trivial⟩

theorem a8866 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0221.g8866 ⟨trivial, a8865, trivial, trivial, trivial⟩

theorem a8867 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0221.g8867 ⟨trivial, trivial, trivial, trivial⟩

theorem a8868 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0221.g8868 ⟨trivial, trivial, a8867, trivial⟩

theorem a8869 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0221.g8869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8870 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8870 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8871 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0221.g8871 ⟨trivial, a8870, trivial⟩

theorem a8872 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0221.g8872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8873 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0221.g8873 ⟨a8872, a8871, trivial, a8869, trivial⟩

theorem a8874 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0221.g8874 ⟨trivial, a8873, trivial⟩

theorem a8875 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0221.g8875 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8876 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0221.g8876 ⟨a8875, a8874, a8868, a8866, trivial, a8863, trivial⟩

theorem a8877 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0221.g8877 ⟨a8876, a8861, a8850, a8844, a8836, trivial⟩

theorem a8878 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0221.g8878 ⟨a8877, a8834, a8825, trivial⟩

theorem a8879 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0221.g8879 ⟨trivial, trivial, trivial, trivial⟩

theorem a8880 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8880 ⟨trivial, a8879, trivial⟩

theorem a8881 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0222.g8881 ⟨a8880, trivial⟩

theorem a8882 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0222.g8882 ⟨trivial, trivial, trivial, trivial⟩

theorem a8883 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8883 ⟨trivial, a8882, trivial⟩

theorem a8884 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0222.g8884 ⟨trivial, a8883, trivial, trivial⟩

theorem a8885 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0222.g8885 ⟨a8884, a8881, trivial⟩

theorem a8886 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0222.g8886 ⟨trivial, trivial, trivial⟩

theorem a8887 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8887 ⟨trivial, a8886, trivial⟩

theorem a8888 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0222.g8888 ⟨trivial, a8887, trivial, trivial⟩

theorem a8889 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0222.g8889 ⟨trivial, trivial, a8888, trivial⟩

theorem a8890 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0222.g8890 ⟨trivial, trivial, trivial⟩

theorem a8891 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8891 ⟨trivial, a8890, trivial⟩

theorem a8892 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0222.g8892 ⟨trivial, a8891, trivial, trivial⟩

theorem a8893 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8893 ⟨trivial, a8892, trivial⟩

theorem a8894 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0222.g8894 ⟨trivial, a8893, a8889, trivial, trivial⟩

theorem a8895 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0222.g8895 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8896 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0222.g8896 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8897 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0222.g8897 ⟨a8896, a8895, trivial⟩

theorem a8898 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8898 ⟨trivial, a8897, trivial⟩

theorem a8899 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0222.g8899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8900 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0222.g8900 ⟨a8899, a8898, trivial, trivial, trivial⟩

theorem a8901 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0222.g8901 ⟨trivial, trivial, trivial, trivial⟩

theorem a8902 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0222.g8902 ⟨a8901, trivial, a8900, trivial⟩

theorem a8903 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0222.g8903 ⟨trivial, trivial, trivial⟩

theorem a8904 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0222.g8904 ⟨trivial, a8903, trivial, trivial⟩

theorem a8905 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0222.g8905 ⟨trivial, trivial, a8904, trivial⟩

theorem a8906 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0222.g8906 ⟨trivial, trivial, trivial⟩

theorem a8907 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8907 ⟨trivial, a8906, trivial⟩

theorem a8908 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0222.g8908 ⟨trivial, a8907, trivial, trivial, trivial⟩

theorem a8909 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0222.g8909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8910 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0222.g8910 ⟨trivial, trivial, trivial, trivial⟩

theorem a8911 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0222.g8911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8912 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0222.g8912 ⟨a8911, a8910, trivial, a8909, trivial, trivial⟩

theorem a8913 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0222.g8913 ⟨trivial, trivial, trivial, trivial⟩

theorem a8914 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0222.g8914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8915 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0222.g8915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8916 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0222.g8916 ⟨a8915, trivial, trivial, trivial, trivial, a8914, trivial⟩

theorem a8917 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0222.g8917 ⟨a8916, a8913, a8912, trivial⟩

theorem a8918 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0222.g8918 ⟨trivial, a8917, trivial⟩

theorem a8919 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0222.g8919 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8920 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0223.g8920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8921 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0223.g8921 ⟨a8920, trivial, a8919, trivial⟩

theorem a8922 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0223.g8922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8923 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0223.g8923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8924 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0223.g8924 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8925 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0223.g8925 ⟨trivial, trivial, trivial, a8924, trivial⟩

theorem a8926 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8926 ⟨trivial, a8925, trivial⟩

theorem a8927 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0223.g8927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8928 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0223.g8928 ⟨a8927, a8926, trivial, a8923, a8922, trivial, trivial, a8921, trivial⟩

theorem a8929 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0223.g8929 ⟨a8928, a8918, a8908, a8905, trivial, trivial⟩

theorem a8930 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0223.g8930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8931 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8931 ⟨trivial, a8930, trivial⟩

theorem a8932 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0223.g8932 ⟨a8931, a8929, trivial⟩

theorem a8933 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0223.g8933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8934 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0223.g8934 ⟨trivial, trivial, a8933, trivial⟩

theorem a8935 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8935 ⟨trivial, a8934, trivial⟩

theorem a8936 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0223.g8936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8937 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0223.g8937 ⟨a8936, a8935, trivial, trivial, trivial, trivial⟩

theorem a8938 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0223.g8938 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8939 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0223.g8939 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8940 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0223.g8940 ⟨trivial, trivial, a8939, trivial⟩

theorem a8941 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0223.g8941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8942 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0223.g8942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8943 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0223.g8943 ⟨a8942, trivial, a8941, trivial⟩

theorem a8944 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8944 ⟨trivial, a8943, trivial⟩

theorem a8945 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0223.g8945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8946 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0223.g8946 ⟨a8945, a8944, trivial, trivial, trivial, trivial, trivial⟩

theorem a8947 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8947 ⟨trivial, a8946, trivial⟩

theorem a8948 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0223.g8948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8949 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0223.g8949 ⟨a8948, trivial⟩

theorem a8950 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0223.g8950 ⟨a8949, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8951 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0223.g8951 ⟨a8950, a8947, a8940, a8938, trivial, trivial, a8937, trivial⟩

theorem a8952 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0223.g8952 ⟨a8951, a8932, a8902, a8894, trivial, trivial⟩

theorem a8953 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0223.g8953 ⟨a8952, a8885, a8878, trivial⟩

theorem a8954 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0223.g8954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8955 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0223.g8955 ⟨a8954, trivial, trivial⟩

theorem a8956 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8956 ⟨trivial, a8955, trivial⟩

theorem a8957 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0223.g8957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8958 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0223.g8958 ⟨a8957, trivial, trivial⟩

theorem a8959 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0223.g8959 ⟨trivial, a8958, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
