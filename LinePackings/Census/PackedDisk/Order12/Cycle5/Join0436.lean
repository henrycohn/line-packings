module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1744
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1745
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1746
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1747
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0435

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a69760 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1744.g69760 ⟨trivial, a69759, trivial, trivial⟩

theorem a69761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1744.g69761 ⟨trivial, trivial, trivial, trivial⟩

theorem a69762 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1744.g69762 ⟨a69761, trivial⟩

theorem a69763 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69763 ⟨trivial, a69762, trivial⟩

theorem a69764 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1744.g69764 ⟨trivial, a69763, a69760, trivial⟩

theorem a69765 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1744.g69765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69766 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1744.g69766 ⟨trivial, trivial, trivial, trivial⟩

theorem a69767 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1744.g69767 ⟨trivial, a69766, a69765, trivial⟩

theorem a69768 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1744.g69768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69769 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1744.g69769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69770 ⟨trivial, a69769, trivial⟩

theorem a69771 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1744.g69771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69772 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1744.g69772 ⟨a69771, a69770, trivial, a69768, trivial⟩

theorem a69773 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1744.g69773 ⟨a69772, trivial⟩

theorem a69774 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69774 ⟨trivial, a69773, trivial⟩

theorem a69775 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1744.g69775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69776 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1744.g69776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69777 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1744.g69777 ⟨a69776, trivial, a69775, trivial⟩

theorem a69778 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69778 ⟨trivial, a69777, trivial⟩

theorem a69779 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1744.g69779 ⟨trivial, trivial, trivial, trivial⟩

theorem a69780 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1744.g69780 ⟨trivial, trivial, trivial, trivial⟩

theorem a69781 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1744.g69781 ⟨a69780, trivial⟩

theorem a69782 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1744.g69782 ⟨a69781, trivial, trivial, trivial, trivial, a69779, trivial⟩

theorem a69783 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1744.g69783 ⟨a69782, a69778, a69774, trivial, trivial, trivial, a69767, trivial⟩

theorem a69784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1744.g69784 ⟨a69783, a69764, trivial, trivial⟩

theorem a69785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1744.g69785 ⟨a69784, trivial, trivial⟩

theorem a69786 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1744.g69786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69787 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1744.g69787 ⟨a69786, trivial, trivial, trivial, trivial⟩

theorem a69788 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1744.g69788 ⟨a69787, a69785, trivial⟩

theorem a69789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1744.g69789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69790 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1744.g69790 ⟨a69789, trivial, trivial⟩

theorem a69791 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1744.g69791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1744.g69792 ⟨a69791, trivial, a69790, trivial⟩

theorem a69793 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1744.g69793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69794 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1744.g69794 ⟨a69793, trivial, trivial⟩

theorem a69795 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69795 ⟨trivial, a69794, trivial⟩

theorem a69796 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69796 ⟨trivial, a69795, trivial⟩

theorem a69797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1744.g69797 ⟨trivial, trivial, trivial, trivial⟩

theorem a69798 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1744.g69798 ⟨trivial, a69797, trivial⟩

theorem a69799 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1744.g69799 ⟨trivial, a69798, trivial, trivial⟩

theorem a69800 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1745.g69800 ⟨trivial, trivial, trivial, a69799, trivial⟩

theorem a69801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1745.g69801 ⟨trivial, trivial, trivial⟩

theorem a69802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1745.g69802 ⟨trivial, a69801, trivial, trivial⟩

theorem a69803 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69803 ⟨trivial, a69802, trivial⟩

theorem a69804 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69804 ⟨trivial, a69803, trivial⟩

theorem a69805 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69805 ⟨trivial, a69804, trivial⟩

theorem a69806 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1745.g69806 ⟨trivial, trivial, trivial, trivial⟩

theorem a69807 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69807 ⟨trivial, a69806, trivial⟩

theorem a69808 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1745.g69808 ⟨trivial, a69807, trivial, trivial⟩

theorem a69809 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1745.g69809 ⟨trivial, trivial, a69808, trivial⟩

theorem a69810 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69810 ⟨trivial, a69809, trivial⟩

theorem a69811 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1745.g69811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69812 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1745.g69812 ⟨a69811, a69810, a69805, trivial, trivial, trivial, trivial, a69800, trivial⟩

theorem a69813 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1745.g69813 ⟨a69812, a69796, trivial, trivial, a69792, trivial⟩

theorem a69814 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1745.g69814 ⟨a69813, a69788, trivial⟩

theorem a69815 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1745.g69815 ⟨trivial, trivial, trivial⟩

theorem a69816 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69816 ⟨trivial, a69815, trivial⟩

theorem a69817 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1745.g69817 ⟨a69816, a69814, trivial⟩

theorem a69818 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1745.g69818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69819 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1745.g69819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69820 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1745.g69820 ⟨a69819, a69818, trivial, trivial⟩

theorem a69821 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1745.g69821 ⟨a69820, trivial, trivial⟩

theorem a69822 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69822 ⟨trivial, a69821, trivial⟩

theorem a69823 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1745.g69823 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69824 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1745.g69824 ⟨a69823, trivial, trivial⟩

theorem a69825 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69825 ⟨trivial, a69824, trivial⟩

theorem a69826 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69826 ⟨trivial, a69825, trivial⟩

theorem a69827 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1745.g69827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69828 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1745.g69828 ⟨a69827, a69826, a69822, trivial⟩

theorem a69829 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1745.g69829 ⟨trivial, trivial, trivial, trivial⟩

theorem a69830 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block1745.g69830 ⟨trivial, trivial, trivial, a69829, trivial, trivial⟩

theorem a69831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1745.g69831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1745.g69832 ⟨a69831, trivial, trivial⟩

theorem a69833 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69833 ⟨trivial, a69832, trivial⟩

theorem a69834 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1745.g69834 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69835 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1745.g69835 ⟨a69834, a69833, trivial⟩

theorem a69836 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1745.g69836 ⟨trivial, trivial, a69835, trivial⟩

theorem a69837 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1745.g69837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69838 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1745.g69838 ⟨trivial, trivial, trivial, trivial⟩

theorem a69839 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1745.g69839 ⟨trivial, a69838, trivial⟩

theorem a69840 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1746.g69840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1746.g69841 ⟨a69840, a69839, a69837, trivial, trivial⟩

theorem a69842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1746.g69842 ⟨a69841, trivial, trivial⟩

theorem a69843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1746.g69843 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69844 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1746.g69844 ⟨a69843, a69842, trivial⟩

theorem a69845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1746.g69845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69846 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1746.g69846 ⟨a69845, trivial, trivial⟩

theorem a69847 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1746.g69847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69848 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1746.g69848 ⟨a69847, a69846, trivial⟩

theorem a69849 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1746.g69849 ⟨trivial, a69848, trivial⟩

theorem a69850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1746.g69850 ⟨trivial, trivial, trivial, trivial⟩

theorem a69851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1746.g69851 ⟨trivial, a69850, trivial⟩

theorem a69852 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1746.g69852 ⟨trivial, a69851, trivial, trivial⟩

theorem a69853 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1746.g69853 ⟨trivial, trivial, a69852, trivial⟩

theorem a69854 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1746.g69854 ⟨trivial, a69853, trivial⟩

theorem a69855 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1746.g69855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69856 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1746.g69856 ⟨a69855, a69854, trivial, trivial, trivial, trivial, trivial⟩

theorem a69857 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1746.g69857 ⟨a69856, a69849, a69844, trivial⟩

theorem a69858 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1746.g69858 ⟨trivial, a69857, trivial⟩

theorem a69859 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1746.g69859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69860 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1746.g69860 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69861 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1746.g69861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69862 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1746.g69862 ⟨trivial, a69861, trivial⟩

theorem a69863 : GoodAt (mkPar 12 5) tab12 [9, 6, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1746.g69863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69864 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 238 Block1746.g69864 ⟨a69863, a69862, trivial, trivial, trivial, a69860, trivial, trivial, trivial, a69859, trivial⟩

theorem a69865 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1746.g69865 ⟨a69864, a69858, a69836, a69830, trivial, trivial, a69828, trivial⟩

theorem a69866 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1746.g69866 ⟨a69865, a69817, a69757, trivial⟩

theorem a69867 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1746.g69867 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69868 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1746.g69868 ⟨a69867, trivial, trivial⟩

theorem a69869 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1746.g69869 ⟨trivial, trivial, a69868, trivial⟩

theorem a69870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1746.g69870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69871 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1746.g69871 ⟨a69870, trivial, trivial⟩

theorem a69872 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1746.g69872 ⟨trivial, a69871, trivial⟩

theorem a69873 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1746.g69873 ⟨trivial, a69872, a69869, trivial⟩

theorem a69874 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1746.g69874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69875 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1746.g69875 ⟨a69874, trivial, trivial⟩

theorem a69876 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1746.g69876 ⟨a69875, trivial⟩

theorem a69877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1746.g69877 ⟨trivial, trivial, trivial, trivial⟩

theorem a69878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1746.g69878 ⟨a69877, a69876, trivial⟩

theorem a69879 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1746.g69879 ⟨trivial, trivial, trivial, trivial⟩

theorem a69880 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69880 ⟨trivial, a69879, trivial⟩

theorem a69881 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1747.g69881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69882 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1747.g69882 ⟨a69881, a69880, trivial, trivial, trivial, trivial⟩

theorem a69883 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1747.g69883 ⟨a69882, a69878, trivial⟩

theorem a69884 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1747.g69884 ⟨trivial, trivial, trivial⟩

theorem a69885 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69885 ⟨trivial, a69884, trivial⟩

theorem a69886 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69886 ⟨trivial, a69885, trivial⟩

theorem a69887 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1747.g69887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69888 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1747.g69888 ⟨a69887, a69886, trivial, trivial⟩

theorem a69889 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1747.g69889 ⟨a69888, trivial, trivial⟩

theorem a69890 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1747.g69890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69891 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1747.g69891 ⟨a69890, a69889, trivial⟩

theorem a69892 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1747.g69892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69893 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1747.g69893 ⟨a69892, trivial, trivial, trivial, trivial, trivial⟩

theorem a69894 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1747.g69894 ⟨a69893, a69891, trivial⟩

theorem a69895 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69895 ⟨trivial, a69894, trivial⟩

theorem a69896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1747.g69896 ⟨trivial, trivial, trivial, trivial⟩

theorem a69897 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1747.g69897 ⟨trivial, trivial, trivial, trivial⟩

theorem a69898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1747.g69898 ⟨trivial, trivial, trivial, trivial⟩

theorem a69899 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69899 ⟨trivial, a69898, trivial⟩

theorem a69900 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1747.g69900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69901 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1747.g69901 ⟨a69900, a69899, a69897, trivial⟩

theorem a69902 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69902 ⟨trivial, a69901, trivial⟩

theorem a69903 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1747.g69903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69904 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1747.g69904 ⟨a69903, a69902, trivial, trivial, trivial, a69896, trivial⟩

theorem a69905 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1747.g69905 ⟨a69904, a69895, a69883, trivial⟩

theorem a69906 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1747.g69906 ⟨trivial, trivial, trivial, trivial⟩

theorem a69907 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1747.g69907 ⟨a69906, trivial⟩

theorem a69908 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1747.g69908 ⟨a69907, trivial⟩

theorem a69909 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1747.g69909 ⟨trivial, trivial, trivial, trivial⟩

theorem a69910 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1747.g69910 ⟨trivial, trivial, trivial, trivial⟩

theorem a69911 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1747.g69911 ⟨a69910, trivial⟩

theorem a69912 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1747.g69912 ⟨trivial, a69911, a69909, trivial⟩

theorem a69913 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1747.g69913 ⟨a69912, a69908, a69905, trivial⟩

theorem a69914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1747.g69914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69915 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1747.g69915 ⟨trivial, trivial, trivial⟩

theorem a69916 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1747.g69916 ⟨a69915, trivial⟩

theorem a69917 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1747.g69917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69918 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1747.g69918 ⟨trivial, trivial, trivial, trivial, a69917, trivial⟩

theorem a69919 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 0, 0, 0, 5, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1747.g69919 ⟨trivial, a69918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
