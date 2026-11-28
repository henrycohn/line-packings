module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1644
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1645
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1646
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1647
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0410

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a65760 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1644.g65760 ⟨trivial, a65759, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65761 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1644.g65761 ⟨a65760, a65757, trivial, trivial⟩

theorem a65762 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65762 ⟨trivial, a65761, trivial⟩

theorem a65763 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1644.g65763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65764 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1644.g65764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65765 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65765 ⟨trivial, a65764, trivial⟩

theorem a65766 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1644.g65766 ⟨trivial, a65765, trivial, trivial, trivial, trivial, trivial, trivial, a65763, trivial⟩

theorem a65767 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1644.g65767 ⟨a65766, a65762, trivial, trivial, trivial, a65753, trivial⟩

theorem a65768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1644.g65768 ⟨a65767, a65747, a65734, trivial⟩

theorem a65769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1644.g65769 ⟨trivial, trivial, trivial⟩

theorem a65770 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65770 ⟨trivial, a65769, trivial⟩

theorem a65771 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1644.g65771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65772 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1644.g65772 ⟨a65771, a65770, trivial⟩

theorem a65773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1644.g65773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1644.g65774 ⟨a65773, trivial, trivial⟩

theorem a65775 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1644.g65775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65776 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1644.g65776 ⟨a65775, trivial, trivial, a65774, trivial⟩

theorem a65777 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65777 ⟨trivial, a65776, trivial⟩

theorem a65778 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1644.g65778 ⟨trivial, trivial, trivial, trivial⟩

theorem a65779 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1644.g65779 ⟨trivial, trivial, trivial, trivial, trivial, a65778, trivial⟩

theorem a65780 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1644.g65780 ⟨a65779, trivial, a65777, trivial⟩

theorem a65781 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1644.g65781 ⟨trivial, trivial, trivial⟩

theorem a65782 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65782 ⟨trivial, a65781, trivial⟩

theorem a65783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1644.g65783 ⟨trivial, trivial, trivial⟩

theorem a65784 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65784 ⟨trivial, a65783, trivial⟩

theorem a65785 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65785 ⟨trivial, a65784, trivial⟩

theorem a65786 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65786 ⟨trivial, a65785, trivial⟩

theorem a65787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1644.g65787 ⟨trivial, trivial, trivial, trivial⟩

theorem a65788 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65788 ⟨trivial, a65787, trivial⟩

theorem a65789 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65789 ⟨trivial, a65788, trivial⟩

theorem a65790 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65790 ⟨trivial, a65789, trivial⟩

theorem a65791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1644.g65791 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65792 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1644.g65792 ⟨trivial, trivial, a65791, trivial⟩

theorem a65793 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1644.g65793 ⟨trivial, trivial, trivial, a65792, trivial⟩

theorem a65794 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1644.g65794 ⟨trivial, trivial, trivial, trivial⟩

theorem a65795 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1644.g65795 ⟨trivial, a65794, trivial⟩

theorem a65796 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1644.g65796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65797 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1644.g65797 ⟨a65796, a65795, trivial, trivial, trivial, trivial, trivial, a65793, trivial⟩

theorem a65798 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1644.g65798 ⟨a65797, a65790, a65786, a65782, trivial, trivial, a65780, trivial⟩

theorem a65799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1644.g65799 ⟨a65798, a65772, trivial, trivial⟩

theorem a65800 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65800 ⟨trivial, a65799, trivial⟩

theorem a65801 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1645.g65801 ⟨trivial, trivial, trivial⟩

theorem a65802 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1645.g65802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65803 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1645.g65803 ⟨a65802, a65801, trivial, trivial⟩

theorem a65804 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1645.g65804 ⟨trivial, trivial, trivial⟩

theorem a65805 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1645.g65805 ⟨trivial, trivial, trivial, trivial⟩

theorem a65806 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65806 ⟨trivial, a65805, trivial⟩

theorem a65807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65807 ⟨trivial, a65806, trivial⟩

theorem a65808 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65808 ⟨trivial, a65807, trivial⟩

theorem a65809 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1645.g65809 ⟨trivial, trivial, trivial⟩

theorem a65810 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1645.g65810 ⟨trivial, trivial, a65809, trivial⟩

theorem a65811 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1645.g65811 ⟨trivial, trivial, trivial, trivial⟩

theorem a65812 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65812 ⟨trivial, a65811, trivial⟩

theorem a65813 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1645.g65813 ⟨trivial, a65812, trivial, trivial, trivial, trivial, trivial, a65810, trivial⟩

theorem a65814 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1645.g65814 ⟨a65813, a65808, a65804, trivial, trivial⟩

theorem a65815 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65815 ⟨trivial, a65814, trivial⟩

theorem a65816 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1645.g65816 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65817 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65817 ⟨trivial, a65816, trivial⟩

theorem a65818 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1645.g65818 ⟨trivial, a65817, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65819 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1645.g65819 ⟨a65818, a65815, trivial, trivial, trivial, trivial, a65803, trivial⟩

theorem a65820 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1645.g65820 ⟨a65819, a65800, trivial, trivial⟩

theorem a65821 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1645.g65821 ⟨trivial, trivial, trivial, trivial⟩

theorem a65822 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1645.g65822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65823 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1645.g65823 ⟨a65822, trivial, trivial, trivial⟩

theorem a65824 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65824 ⟨trivial, a65823, trivial⟩

theorem a65825 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1645.g65825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1645.g65826 ⟨a65825, a65824, a65821, trivial, trivial⟩

theorem a65827 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1645.g65827 ⟨trivial, trivial, trivial⟩

theorem a65828 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1645.g65828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1645.g65829 ⟨a65828, trivial, a65827, trivial, trivial⟩

theorem a65830 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65830 ⟨trivial, a65829, trivial⟩

theorem a65831 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1645.g65831 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65832 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65832 ⟨trivial, a65831, trivial⟩

theorem a65833 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1645.g65833 ⟨trivial, a65832, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65834 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1645.g65834 ⟨a65833, a65830, trivial, trivial, trivial⟩

theorem a65835 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65835 ⟨trivial, a65834, trivial⟩

theorem a65836 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1645.g65836 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65837 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1645.g65837 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65838 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1645.g65838 ⟨trivial, a65837, trivial⟩

theorem a65839 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1645.g65839 ⟨trivial, a65838, trivial, trivial, trivial, trivial, trivial, a65836, trivial⟩

theorem a65840 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1646.g65840 ⟨a65839, a65835, trivial, trivial, a65826, trivial⟩

theorem a65841 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1646.g65841 ⟨a65840, a65820, trivial⟩

theorem a65842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1646.g65842 ⟨trivial, trivial, trivial, trivial⟩

theorem a65843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65843 ⟨trivial, a65842, trivial⟩

theorem a65844 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1646.g65844 ⟨trivial, a65843, trivial, trivial⟩

theorem a65845 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65845 ⟨trivial, a65844, trivial⟩

theorem a65846 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65846 ⟨trivial, a65845, trivial⟩

theorem a65847 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1646.g65847 ⟨a65846, a65841, trivial⟩

theorem a65848 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1646.g65848 ⟨trivial, trivial, trivial, trivial⟩

theorem a65849 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65849 ⟨trivial, a65848, trivial⟩

theorem a65850 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1646.g65850 ⟨trivial, trivial, trivial, trivial⟩

theorem a65851 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1646.g65851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a65850, trivial⟩

theorem a65852 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1646.g65852 ⟨a65851, a65849, trivial, trivial⟩

theorem a65853 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65853 ⟨trivial, a65852, trivial⟩

theorem a65854 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1646.g65854 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65855 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65855 ⟨trivial, a65854, trivial⟩

theorem a65856 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1646.g65856 ⟨trivial, a65855, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65857 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1646.g65857 ⟨a65856, a65853, trivial, trivial⟩

theorem a65858 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1646.g65858 ⟨trivial, trivial, trivial⟩

theorem a65859 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1646.g65859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1646.g65860 ⟨a65859, a65858, trivial, trivial⟩

theorem a65861 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65861 ⟨trivial, a65860, trivial⟩

theorem a65862 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1646.g65862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65863 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1646.g65863 ⟨a65862, a65861, trivial, trivial⟩

theorem a65864 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65864 ⟨trivial, a65863, trivial⟩

theorem a65865 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1646.g65865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65866 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1646.g65866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65867 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65867 ⟨trivial, a65866, trivial⟩

theorem a65868 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1646.g65868 ⟨trivial, a65867, trivial, trivial, trivial, trivial, a65865, trivial⟩

theorem a65869 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1646.g65869 ⟨a65868, a65864, trivial, a65857, trivial⟩

theorem a65870 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1646.g65870 ⟨trivial, trivial, trivial, trivial⟩

theorem a65871 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1646.g65871 ⟨trivial, trivial, trivial⟩

theorem a65872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1646.g65872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65873 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65873 ⟨trivial, a65872, trivial⟩

theorem a65874 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1646.g65874 ⟨trivial, trivial, a65873, trivial⟩

theorem a65875 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1646.g65875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65876 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block1646.g65876 ⟨a65875, trivial, trivial, trivial, trivial, trivial, trivial, a65874, trivial⟩

theorem a65877 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1646.g65877 ⟨a65876, a65871, trivial, trivial⟩

theorem a65878 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1646.g65878 ⟨trivial, a65877, trivial⟩

theorem a65879 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1646.g65879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65880 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65880 ⟨trivial, a65879, trivial⟩

theorem a65881 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1647.g65881 ⟨trivial, a65880, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65882 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1647.g65882 ⟨a65881, a65878, a65870, trivial, trivial⟩

theorem a65883 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1647.g65883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65884 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1647.g65884 ⟨a65883, trivial, trivial, trivial⟩

theorem a65885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65885 ⟨trivial, a65884, trivial⟩

theorem a65886 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65886 ⟨trivial, a65885, trivial⟩

theorem a65887 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1647.g65887 ⟨trivial, trivial, trivial⟩

theorem a65888 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1647.g65888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65889 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1647.g65889 ⟨a65888, a65887, trivial, trivial⟩

theorem a65890 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65890 ⟨trivial, a65889, trivial⟩

theorem a65891 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1647.g65891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1647.g65892 ⟨a65891, a65890, a65886, trivial, trivial⟩

theorem a65893 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65893 ⟨trivial, a65892, trivial⟩

theorem a65894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1647.g65894 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65895 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1647.g65895 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65896 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65896 ⟨trivial, a65895, trivial⟩

theorem a65897 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1647.g65897 ⟨trivial, a65896, trivial, trivial, trivial, a65894, trivial⟩

theorem a65898 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1647.g65898 ⟨a65897, a65893, a65882, trivial⟩

theorem a65899 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65899 ⟨trivial, a65898, trivial⟩

theorem a65900 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1647.g65900 ⟨trivial, trivial, trivial, trivial⟩

theorem a65901 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65901 ⟨trivial, a65900, trivial⟩

theorem a65902 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1647.g65902 ⟨trivial, a65901, trivial, trivial, trivial⟩

theorem a65903 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1647.g65903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65904 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65904 ⟨trivial, a65903, trivial⟩

theorem a65905 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1647.g65905 ⟨trivial, a65904, trivial, trivial, a65902, trivial⟩

theorem a65906 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1647.g65906 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65907 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65907 ⟨trivial, a65906, trivial⟩

theorem a65908 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1647.g65908 ⟨trivial, a65907, trivial, trivial, trivial, trivial⟩

theorem a65909 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1647.g65909 ⟨trivial, trivial, trivial, trivial⟩

theorem a65910 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1647.g65910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65911 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65911 ⟨trivial, a65910, trivial⟩

theorem a65912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1647.g65912 ⟨trivial, a65911, a65909, trivial, trivial, trivial⟩

theorem a65913 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65913 ⟨trivial, a65912, trivial⟩

theorem a65914 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1647.g65914 ⟨trivial, a65913, trivial, a65908, trivial⟩

theorem a65915 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1647.g65915 ⟨trivial, a65914, trivial⟩

theorem a65916 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1647.g65916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65917 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1647.g65917 ⟨a65916, trivial⟩

theorem a65918 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1647.g65918 ⟨a65917, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65919 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1647.g65919 ⟨a65918, a65915, trivial, trivial, trivial, trivial, trivial, a65905, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
