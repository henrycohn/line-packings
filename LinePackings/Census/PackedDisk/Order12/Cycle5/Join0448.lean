module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1792
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1793
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1794
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1795
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0443
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0445
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0446
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0447

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a71680 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1792.g71680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71681 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1792.g71681 ⟨a71680, trivial, trivial⟩

theorem a71682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1792.g71682 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71683 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1792.g71683 ⟨a71682, a71681, trivial⟩

theorem a71684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1792.g71684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1792.g71685 ⟨a71684, trivial, trivial⟩

theorem a71686 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1792.g71686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1792.g71687 ⟨a71686, a71685, trivial⟩

theorem a71688 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71688 ⟨trivial, a71687, trivial⟩

theorem a71689 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1792.g71689 ⟨trivial, trivial, trivial, trivial⟩

theorem a71690 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71690 ⟨trivial, a71689, trivial⟩

theorem a71691 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1792.g71691 ⟨trivial, a71690, trivial, trivial⟩

theorem a71692 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block1792.g71692 ⟨trivial, trivial, a71691, trivial, trivial, trivial, trivial⟩

theorem a71693 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1792.g71693 ⟨a71692, a71688, a71683, trivial⟩

theorem a71694 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71694 ⟨trivial, a71693, trivial⟩

theorem a71695 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1792.g71695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71696 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1792.g71696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71697 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71697 ⟨trivial, a71696, trivial⟩

theorem a71698 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1792.g71698 ⟨trivial, a71697, trivial, trivial, trivial, trivial, a71695, trivial⟩

theorem a71699 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1792.g71699 ⟨a71698, a71694, trivial, a71679, trivial⟩

theorem a71700 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71700 ⟨trivial, a71699, trivial⟩

theorem a71701 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1792.g71701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71702 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1792.g71702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71703 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71703 ⟨trivial, a71702, trivial⟩

theorem a71704 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1792.g71704 ⟨trivial, a71703, trivial, trivial, a71701, trivial⟩

theorem a71705 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1792.g71705 ⟨trivial, trivial, trivial, trivial⟩

theorem a71706 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71706 ⟨trivial, a71705, trivial⟩

theorem a71707 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1792.g71707 ⟨trivial, a71706, trivial, trivial, trivial, trivial⟩

theorem a71708 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1792.g71708 ⟨trivial, trivial, trivial, trivial⟩

theorem a71709 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71709 ⟨trivial, a71708, trivial⟩

theorem a71710 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1792.g71710 ⟨trivial, a71709, trivial, trivial, trivial, trivial⟩

theorem a71711 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71711 ⟨trivial, a71710, trivial⟩

theorem a71712 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1792.g71712 ⟨trivial, a71711, trivial, a71707, trivial⟩

theorem a71713 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1792.g71713 ⟨a71712, trivial⟩

theorem a71714 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1792.g71714 ⟨trivial, trivial, trivial, trivial⟩

theorem a71715 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1792.g71715 ⟨trivial, a71714, trivial, trivial⟩

theorem a71716 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1792.g71716 ⟨trivial, a71715, trivial⟩

theorem a71717 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1792.g71717 ⟨trivial, a71716, trivial, trivial, trivial⟩

theorem a71718 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1792.g71718 ⟨trivial, trivial, trivial, trivial⟩

theorem a71719 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1792.g71719 ⟨trivial, trivial, trivial, trivial⟩

theorem a71720 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71720 ⟨trivial, a71719, trivial⟩

theorem a71721 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1793.g71721 ⟨trivial, a71720, trivial, trivial⟩

theorem a71722 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1793.g71722 ⟨trivial, trivial, trivial, trivial⟩

theorem a71723 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1793.g71723 ⟨trivial, a71722, trivial, trivial⟩

theorem a71724 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71724 ⟨trivial, a71723, trivial⟩

theorem a71725 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1793.g71725 ⟨trivial, a71724, a71721, a71718, trivial⟩

theorem a71726 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71726 ⟨trivial, a71725, trivial⟩

theorem a71727 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1793.g71727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71728 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1793.g71728 ⟨a71727, a71726, trivial, trivial, a71717, trivial⟩

theorem a71729 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1793.g71729 ⟨a71728, trivial⟩

theorem a71730 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1793.g71730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71731 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1793.g71731 ⟨a71730, trivial⟩

theorem a71732 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1793.g71732 ⟨a71731, a71729, a71713, trivial, trivial, trivial, a71704, trivial⟩

theorem a71733 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1793.g71733 ⟨a71732, a71700, a71669, a71581, trivial, trivial, a71568, trivial⟩

theorem a71734 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1793.g71734 ⟨a71733, a71549, a71462, trivial, trivial, a71377, trivial⟩

theorem a71735 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1793.g71735 ⟨a71734, a71312, trivial, trivial, a71203, trivial⟩

theorem a71736 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1793.g71736 ⟨a71735, a71014, trivial⟩

theorem a71737 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1793.g71737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71738 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1793.g71738 ⟨a71737, trivial, trivial, trivial, trivial⟩

theorem a71739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1793.g71739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71740 ⟨trivial, a71739, trivial⟩

theorem a71741 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71741 ⟨trivial, a71740, trivial⟩

theorem a71742 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1793.g71742 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71743 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1793.g71743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a71742, trivial⟩

theorem a71744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1793.g71744 ⟨a71743, a71741, a71738, trivial⟩

theorem a71745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71745 ⟨trivial, a71744, trivial⟩

theorem a71746 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1793.g71746 ⟨trivial, trivial, trivial, trivial⟩

theorem a71747 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1793.g71747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71748 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71748 ⟨trivial, a71747, trivial⟩

theorem a71749 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1793.g71749 ⟨trivial, a71748, trivial, trivial, trivial, a71746, trivial⟩

theorem a71750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1793.g71750 ⟨a71749, a71745, trivial, trivial⟩

theorem a71751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1793.g71751 ⟨trivial, trivial, trivial, trivial⟩

theorem a71752 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71752 ⟨trivial, a71751, trivial⟩

theorem a71753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1793.g71753 ⟨trivial, a71752, trivial, trivial, trivial⟩

theorem a71754 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1793.g71754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71755 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71755 ⟨trivial, a71754, trivial⟩

theorem a71756 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1793.g71756 ⟨trivial, a71755, trivial, trivial, trivial⟩

theorem a71757 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1793.g71757 ⟨trivial, a71756, trivial⟩

theorem a71758 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1793.g71758 ⟨trivial, a71757, trivial, trivial, a71753, trivial⟩

theorem a71759 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1793.g71759 ⟨a71758, a71750, trivial⟩

theorem a71760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1794.g71760 ⟨a71759, trivial⟩

theorem a71761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1794.g71761 ⟨a71760, trivial, trivial⟩

theorem a71762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1794.g71762 ⟨a71761, trivial⟩

theorem a71763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1794.g71763 ⟨a71762, trivial⟩

theorem a71764 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1794.g71764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71765 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1794.g71765 ⟨a71764, trivial, trivial⟩

theorem a71766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1794.g71766 ⟨trivial, trivial, a71765, trivial⟩

theorem a71767 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1794.g71767 ⟨trivial, trivial, trivial, trivial⟩

theorem a71768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71768 ⟨trivial, a71767, trivial⟩

theorem a71769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71769 ⟨trivial, a71768, trivial⟩

theorem a71770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1794.g71770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71771 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1794.g71771 ⟨a71770, a71769, trivial, trivial⟩

theorem a71772 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71772 ⟨trivial, a71771, trivial⟩

theorem a71773 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71773 ⟨trivial, a71772, trivial⟩

theorem a71774 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1794.g71774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71775 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1794.g71775 ⟨trivial, trivial, a71774, trivial⟩

theorem a71776 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71776 ⟨trivial, a71775, trivial⟩

theorem a71777 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1794.g71777 ⟨trivial, a71776, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1794.g71778 ⟨a71777, a71773, trivial, trivial, a71766, trivial⟩

theorem a71779 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1794.g71779 ⟨a71778, trivial, trivial⟩

theorem a71780 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1794.g71780 ⟨trivial, trivial, trivial⟩

theorem a71781 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71781 ⟨trivial, a71780, trivial⟩

theorem a71782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71782 ⟨trivial, a71781, trivial⟩

theorem a71783 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1794.g71783 ⟨trivial, trivial, trivial⟩

theorem a71784 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1794.g71784 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1794.g71785 ⟨a71784, a71783, trivial⟩

theorem a71786 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1794.g71786 ⟨trivial, trivial, trivial⟩

theorem a71787 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1794.g71787 ⟨trivial, trivial, trivial⟩

theorem a71788 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71788 ⟨trivial, a71787, trivial⟩

theorem a71789 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1794.g71789 ⟨trivial, trivial, trivial, trivial⟩

theorem a71790 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1794.g71790 ⟨trivial, trivial, trivial, trivial, trivial, a71789, trivial⟩

theorem a71791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1794.g71791 ⟨a71790, a71788, a71786, trivial, trivial, a71785, trivial⟩

theorem a71792 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1794.g71792 ⟨a71791, a71782, trivial, trivial⟩

theorem a71793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1794.g71793 ⟨trivial, trivial, trivial⟩

theorem a71794 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71794 ⟨trivial, a71793, trivial⟩

theorem a71795 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1794.g71795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71796 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1794.g71796 ⟨a71795, a71794, trivial, trivial, trivial⟩

theorem a71797 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1794.g71797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71798 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71798 ⟨trivial, a71797, trivial⟩

theorem a71799 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1794.g71799 ⟨trivial, a71798, trivial⟩

theorem a71800 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1795.g71800 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71801 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1795.g71801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a71800, trivial⟩

theorem a71802 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block1795.g71802 ⟨a71801, trivial, a71799, trivial, trivial, a71796, trivial⟩

theorem a71803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1795.g71803 ⟨a71802, trivial, a71792, trivial⟩

theorem a71804 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1795.g71804 ⟨trivial, trivial, trivial, trivial⟩

theorem a71805 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1795.g71805 ⟨trivial, a71804, trivial⟩

theorem a71806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1795.g71806 ⟨a71805, a71803, trivial⟩

theorem a71807 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1795.g71807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71808 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1795.g71808 ⟨a71807, trivial, trivial, trivial⟩

theorem a71809 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1795.g71809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71810 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1795.g71810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a71809, trivial⟩

theorem a71811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1795.g71811 ⟨a71810, trivial, trivial, a71808, trivial⟩

theorem a71812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1795.g71812 ⟨trivial, trivial, trivial⟩

theorem a71813 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1795.g71813 ⟨trivial, a71812, trivial⟩

theorem a71814 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1795.g71814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71815 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1795.g71815 ⟨a71814, a71813, trivial, trivial, trivial⟩

theorem a71816 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1795.g71816 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71817 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1795.g71817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a71816, trivial⟩

theorem a71818 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1795.g71818 ⟨a71817, trivial, trivial, a71815, trivial⟩

theorem a71819 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1795.g71819 ⟨trivial, a71818, trivial⟩

theorem a71820 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1795.g71820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71821 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1795.g71821 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71822 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1795.g71822 ⟨trivial, a71821, trivial⟩

theorem a71823 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1795.g71823 ⟨trivial, a71822, trivial, trivial, trivial, trivial⟩

theorem a71824 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1795.g71824 ⟨trivial, a71823, trivial⟩

theorem a71825 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1795.g71825 ⟨trivial, a71824, trivial, trivial, trivial, trivial, trivial, a71820, trivial⟩

theorem a71826 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1795.g71826 ⟨a71825, a71819, trivial, trivial, trivial, a71811, trivial⟩

theorem a71827 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1795.g71827 ⟨a71826, a71806, trivial, trivial⟩

theorem a71828 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1795.g71828 ⟨a71827, trivial⟩

theorem a71829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1795.g71829 ⟨trivial, trivial, trivial, trivial⟩

theorem a71830 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1795.g71830 ⟨trivial, a71829, trivial⟩

theorem a71831 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1795.g71831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71832 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1795.g71832 ⟨a71831, a71830, trivial, trivial⟩

theorem a71833 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1795.g71833 ⟨a71832, trivial⟩

theorem a71834 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1795.g71834 ⟨a71833, a71828, trivial⟩

theorem a71835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1795.g71835 ⟨trivial, trivial, trivial⟩

theorem a71836 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1795.g71836 ⟨trivial, trivial, trivial⟩

theorem a71837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1795.g71837 ⟨trivial, a71836, trivial, trivial, trivial, a71835, trivial⟩

theorem a71838 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1795.g71838 ⟨a71837, trivial, trivial⟩

theorem a71839 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1795.g71839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
