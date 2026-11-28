module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2292
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2293
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2294
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2295
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0570
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0571
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0572

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a91680 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2292.g91680 ⟨a91679, a91674, a91669, trivial⟩

theorem a91681 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2292.g91681 ⟨trivial, trivial, trivial⟩

theorem a91682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91682 ⟨trivial, a91681, trivial⟩

theorem a91683 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2292.g91683 ⟨trivial, trivial, a91682, trivial⟩

theorem a91684 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2292.g91684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2292.g91685 ⟨a91684, trivial, trivial, trivial, trivial⟩

theorem a91686 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2292.g91686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91687 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91687 ⟨trivial, a91686, trivial⟩

theorem a91688 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91688 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91689 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2292.g91689 ⟨trivial, trivial, trivial, trivial, trivial, a91688, trivial⟩

theorem a91690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2292.g91690 ⟨a91689, a91687, trivial, a91685, trivial⟩

theorem a91691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91691 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2292.g91692 ⟨trivial, trivial, trivial, trivial, a91691, trivial⟩

theorem a91693 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2292.g91693 ⟨a91692, a91690, trivial⟩

theorem a91694 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91695 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91696 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91696 ⟨trivial, a91695, trivial⟩

theorem a91697 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2292.g91697 ⟨trivial, a91696, a91694, trivial⟩

theorem a91698 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2292.g91698 ⟨trivial, trivial, trivial, trivial⟩

theorem a91699 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91699 ⟨trivial, a91698, trivial⟩

theorem a91700 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2292.g91700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91701 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2292.g91701 ⟨a91700, a91699, trivial, trivial, trivial, a91697, trivial⟩

theorem a91702 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2292.g91702 ⟨a91701, trivial, a91693, trivial⟩

theorem a91703 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91703 ⟨trivial, a91702, trivial⟩

theorem a91704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2292.g91704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91705 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2292.g91705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91706 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91706 ⟨trivial, a91705, trivial⟩

theorem a91707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2292.g91707 ⟨trivial, a91706, trivial, trivial, a91704, trivial⟩

theorem a91708 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91708 ⟨trivial, a91707, trivial⟩

theorem a91709 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2292.g91709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91710 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2292.g91710 ⟨a91709, trivial, trivial, a91708, trivial⟩

theorem a91711 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91712 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2292.g91712 ⟨trivial, trivial, a91711, trivial⟩

theorem a91713 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91714 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2292.g91714 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2292.g91715 ⟨trivial, trivial, trivial, trivial, a91714, trivial⟩

theorem a91716 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2292.g91716 ⟨trivial, trivial, a91715, trivial⟩

theorem a91717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2292.g91717 ⟨trivial, trivial, trivial, trivial⟩

theorem a91718 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2292.g91718 ⟨trivial, a91717, trivial⟩

theorem a91719 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2292.g91719 ⟨trivial, a91718, trivial, a91716, trivial⟩

theorem a91720 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2293.g91720 ⟨trivial, a91719, trivial⟩

theorem a91721 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2293.g91721 ⟨trivial, trivial, trivial⟩

theorem a91722 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2293.g91722 ⟨trivial, trivial, trivial, a91721, trivial⟩

theorem a91723 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2293.g91723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91724 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2293.g91724 ⟨a91723, trivial⟩

theorem a91725 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2293.g91725 ⟨a91724, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a91722, trivial⟩

theorem a91726 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 102 Block2293.g91726 ⟨a91725, a91720, trivial, trivial, a91713, a91712, trivial, trivial, a91710, trivial⟩

theorem a91727 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2293.g91727 ⟨a91726, a91703, a91683, a91680, trivial, trivial⟩

theorem a91728 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2293.g91728 ⟨trivial, trivial, trivial, trivial⟩

theorem a91729 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2293.g91729 ⟨a91728, trivial, trivial⟩

theorem a91730 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2293.g91730 ⟨trivial, trivial, trivial, trivial⟩

theorem a91731 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2293.g91731 ⟨a91730, a91729, trivial⟩

theorem a91732 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2293.g91732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91733 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2293.g91733 ⟨trivial, trivial, trivial⟩

theorem a91734 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2293.g91734 ⟨trivial, trivial, a91733, trivial⟩

theorem a91735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2293.g91735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91736 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2293.g91736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91737 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2293.g91737 ⟨a91736, trivial, a91735, trivial⟩

theorem a91738 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2293.g91738 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91739 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2293.g91739 ⟨trivial, trivial, trivial, trivial, trivial, a91738, trivial⟩

theorem a91740 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2293.g91740 ⟨a91739, trivial, a91737, trivial⟩

theorem a91741 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2293.g91741 ⟨trivial, a91740, trivial⟩

theorem a91742 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2293.g91742 ⟨trivial, trivial, trivial, trivial⟩

theorem a91743 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2293.g91743 ⟨trivial, trivial, trivial, a91742, trivial⟩

theorem a91744 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2293.g91744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91745 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2293.g91745 ⟨trivial, a91744, trivial⟩

theorem a91746 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2293.g91746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91747 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2293.g91747 ⟨a91746, a91745, trivial, trivial, trivial, trivial, trivial, a91743, trivial⟩

theorem a91748 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2293.g91748 ⟨a91747, a91741, a91734, a91732, trivial, trivial⟩

theorem a91749 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2293.g91749 ⟨trivial, a91748, trivial⟩

theorem a91750 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2293.g91750 ⟨trivial, trivial, trivial, trivial⟩

theorem a91751 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2293.g91751 ⟨a91750, a91749, trivial⟩

theorem a91752 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2293.g91752 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91753 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2293.g91753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91754 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2293.g91754 ⟨a91753, trivial, trivial, a91752, trivial⟩

theorem a91755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2293.g91755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91756 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2293.g91756 ⟨trivial, trivial, trivial, trivial, a91755, trivial⟩

theorem a91757 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2293.g91757 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91758 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2293.g91758 ⟨a91757, a91756, trivial⟩

theorem a91759 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2293.g91759 ⟨trivial, trivial, trivial, trivial⟩

theorem a91760 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2294.g91760 ⟨trivial, trivial, trivial, trivial, a91759, trivial⟩

theorem a91761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2294.g91761 ⟨a91760, a91758, trivial⟩

theorem a91762 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91762 ⟨trivial, a91761, trivial⟩

theorem a91763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2294.g91763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91764 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91764 ⟨trivial, a91763, trivial⟩

theorem a91765 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2294.g91765 ⟨trivial, trivial, a91764, trivial⟩

theorem a91766 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2294.g91766 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91767 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2294.g91767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91768 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2294.g91768 ⟨trivial, trivial, a91767, trivial⟩

theorem a91769 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2294.g91769 ⟨trivial, trivial, a91768, trivial⟩

theorem a91770 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91770 ⟨trivial, a91769, trivial⟩

theorem a91771 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2294.g91771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91772 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 54 Block2294.g91772 ⟨a91771, a91770, trivial, trivial, a91766, trivial, trivial, a91765, trivial⟩

theorem a91773 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2294.g91773 ⟨a91772, a91762, a91754, trivial, trivial⟩

theorem a91774 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91774 ⟨trivial, a91773, trivial⟩

theorem a91775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2294.g91775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91776 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2294.g91776 ⟨trivial, trivial, trivial, a91775, trivial⟩

theorem a91777 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2294.g91777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2294.g91778 ⟨trivial, trivial, trivial, trivial, a91777, trivial⟩

theorem a91779 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91779 ⟨trivial, a91778, trivial⟩

theorem a91780 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2294.g91780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91781 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2294.g91781 ⟨a91780, trivial, trivial, a91779, trivial⟩

theorem a91782 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91782 ⟨trivial, a91781, trivial⟩

theorem a91783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2294.g91783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91784 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2294.g91784 ⟨a91783, trivial⟩

theorem a91785 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2294.g91785 ⟨trivial, trivial, trivial, a91784, trivial⟩

theorem a91786 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2294.g91786 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91787 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2294.g91787 ⟨a91786, trivial⟩

theorem a91788 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2294.g91788 ⟨a91787, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a91785, trivial⟩

theorem a91789 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 13 Block2294.g91789 ⟨a91788, a91782, trivial, trivial, a91776, trivial, trivial⟩

theorem a91790 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2294.g91790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91791 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91791 ⟨trivial, a91790, trivial⟩

theorem a91792 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2294.g91792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91793 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2294.g91793 ⟨a91792, a91791, trivial, trivial, trivial, trivial, trivial⟩

theorem a91794 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91794 ⟨trivial, a91793, trivial⟩

theorem a91795 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91795 ⟨trivial, a91794, trivial⟩

theorem a91796 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2294.g91796 ⟨trivial, trivial, trivial, trivial⟩

theorem a91797 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2294.g91797 ⟨trivial, trivial, a91796, trivial⟩

theorem a91798 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2294.g91798 ⟨trivial, a91797, trivial⟩

theorem a91799 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2294.g91799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91800 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2295.g91800 ⟨a91799, a91798, trivial, trivial, trivial, trivial⟩

theorem a91801 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91801 ⟨trivial, a91800, trivial⟩

theorem a91802 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2295.g91802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91803 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2295.g91803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a91802, trivial⟩

theorem a91804 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2295.g91804 ⟨a91803, a91801, a91795, trivial, trivial, trivial, trivial, a91789, trivial⟩

theorem a91805 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2295.g91805 ⟨a91804, a91774, a91751, a91731, trivial, trivial, trivial, a91727, trivial⟩

theorem a91806 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2295.g91806 ⟨a91805, a91663, a91589, a91507, trivial, trivial, a91495, trivial⟩

theorem a91807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2295.g91807 ⟨a91806, a91339, trivial, trivial⟩

theorem a91808 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2295.g91808 ⟨trivial, trivial, trivial⟩

theorem a91809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91809 ⟨trivial, a91808, trivial⟩

theorem a91810 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2295.g91810 ⟨trivial, trivial, trivial⟩

theorem a91811 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2295.g91811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2295.g91812 ⟨a91811, trivial, a91810, trivial⟩

theorem a91813 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2295.g91813 ⟨trivial, trivial, trivial⟩

theorem a91814 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91814 ⟨trivial, a91813, trivial⟩

theorem a91815 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2295.g91815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91816 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2295.g91816 ⟨trivial, trivial, trivial, trivial, trivial, a91815, trivial⟩

theorem a91817 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2295.g91817 ⟨a91816, a91814, trivial, trivial, trivial, a91812, trivial⟩

theorem a91818 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2295.g91818 ⟨a91817, a91809, trivial, trivial⟩

theorem a91819 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91819 ⟨trivial, a91818, trivial⟩

theorem a91820 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2295.g91820 ⟨trivial, trivial, trivial, trivial⟩

theorem a91821 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2295.g91821 ⟨a91820, a91819, trivial⟩

theorem a91822 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2295.g91822 ⟨trivial, trivial, trivial⟩

theorem a91823 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2295.g91823 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91824 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91824 ⟨trivial, a91823, trivial⟩

theorem a91825 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2295.g91825 ⟨trivial, trivial, a91824, trivial⟩

theorem a91826 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2295.g91826 ⟨trivial, trivial, trivial, trivial⟩

theorem a91827 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91827 ⟨trivial, a91826, trivial⟩

theorem a91828 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2295.g91828 ⟨trivial, a91827, trivial, trivial, trivial, trivial, trivial, a91825, trivial⟩

theorem a91829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2295.g91829 ⟨a91828, trivial, a91822, trivial, trivial⟩

theorem a91830 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2295.g91830 ⟨trivial, trivial, trivial⟩

theorem a91831 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91831 ⟨trivial, a91830, trivial⟩

theorem a91832 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2295.g91832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91833 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2295.g91833 ⟨a91832, a91831, trivial, trivial, trivial⟩

theorem a91834 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91834 ⟨trivial, a91833, trivial⟩

theorem a91835 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2295.g91835 ⟨trivial, a91834, trivial⟩

theorem a91836 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2295.g91836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91837 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2295.g91837 ⟨a91836, trivial, trivial, trivial⟩

theorem a91838 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2295.g91838 ⟨a91837, trivial⟩

theorem a91839 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2295.g91839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
