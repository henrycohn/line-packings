module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2192
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2193
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2194
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2195
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0547

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a87680 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2192.g87680 ⟨a87679, trivial⟩

theorem a87681 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87681 ⟨trivial, a87680, trivial⟩

theorem a87682 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2192.g87682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87683 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2192.g87683 ⟨a87682, trivial, trivial⟩

theorem a87684 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87684 ⟨trivial, a87683, trivial⟩

theorem a87685 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2192.g87685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87686 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2192.g87686 ⟨a87685, a87684, a87681, trivial⟩

theorem a87687 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87687 ⟨trivial, trivial, trivial, trivial⟩

theorem a87688 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2192.g87688 ⟨trivial, trivial, a87687, trivial⟩

theorem a87689 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87689 ⟨trivial, trivial, trivial, trivial⟩

theorem a87690 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2192.g87690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87691 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2192.g87691 ⟨a87690, a87689, a87688, trivial⟩

theorem a87692 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2192.g87692 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87693 ⟨trivial, a87692, trivial⟩

theorem a87694 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2192.g87694 ⟨trivial, a87693, trivial, trivial, trivial⟩

theorem a87695 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2192.g87695 ⟨a87694, trivial⟩

theorem a87696 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87696 ⟨trivial, a87695, trivial⟩

theorem a87697 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87697 ⟨trivial, trivial, trivial, trivial⟩

theorem a87698 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2192.g87698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87699 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2192.g87699 ⟨a87698, trivial, a87697, trivial⟩

theorem a87700 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87700 ⟨trivial, a87699, trivial⟩

theorem a87701 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87701 ⟨trivial, trivial, trivial, trivial⟩

theorem a87702 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87702 ⟨trivial, trivial, trivial, trivial⟩

theorem a87703 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2192.g87703 ⟨a87702, trivial⟩

theorem a87704 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2192.g87704 ⟨a87703, trivial, trivial, trivial, trivial, a87701, trivial⟩

theorem a87705 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2192.g87705 ⟨a87704, a87700, a87696, trivial, trivial, trivial, a87691, trivial⟩

theorem a87706 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2192.g87706 ⟨a87705, a87686, a87671, trivial, trivial⟩

theorem a87707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2192.g87707 ⟨a87706, trivial, trivial⟩

theorem a87708 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87708 ⟨trivial, trivial, trivial, trivial⟩

theorem a87709 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87709 ⟨trivial, a87708, trivial⟩

theorem a87710 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2192.g87710 ⟨trivial, a87709, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2192.g87711 ⟨a87710, trivial, trivial⟩

theorem a87712 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87712 ⟨trivial, trivial, trivial, trivial⟩

theorem a87713 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2192.g87713 ⟨trivial, trivial, trivial, trivial⟩

theorem a87714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2192.g87714 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87715 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87715 ⟨trivial, a87714, trivial⟩

theorem a87716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2192.g87716 ⟨trivial, a87715, trivial, trivial, trivial⟩

theorem a87717 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2192.g87717 ⟨a87716, trivial⟩

theorem a87718 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2192.g87718 ⟨trivial, a87717, trivial⟩

theorem a87719 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2192.g87719 ⟨trivial, trivial, a87718, trivial⟩

theorem a87720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2193.g87720 ⟨trivial, trivial, trivial, trivial⟩

theorem a87721 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87721 ⟨trivial, a87720, trivial⟩

theorem a87722 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2193.g87722 ⟨trivial, a87721, trivial, trivial⟩

theorem a87723 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87723 ⟨trivial, a87722, trivial⟩

theorem a87724 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 70 Block2193.g87724 ⟨trivial, a87723, a87719, a87713, trivial, trivial, a87712, trivial⟩

theorem a87725 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2193.g87725 ⟨a87724, trivial, trivial, a87711, trivial⟩

theorem a87726 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2193.g87726 ⟨a87725, a87707, trivial⟩

theorem a87727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2193.g87727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87728 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2193.g87728 ⟨a87727, trivial, trivial⟩

theorem a87729 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2193.g87729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2193.g87730 ⟨a87729, trivial, trivial⟩

theorem a87731 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87731 ⟨trivial, a87730, trivial⟩

theorem a87732 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2193.g87732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2193.g87733 ⟨a87732, a87731, a87728, trivial⟩

theorem a87734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2193.g87734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87735 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2193.g87735 ⟨a87734, trivial, trivial⟩

theorem a87736 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87736 ⟨trivial, a87735, trivial⟩

theorem a87737 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87737 ⟨trivial, a87736, trivial⟩

theorem a87738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2193.g87738 ⟨trivial, trivial, trivial, trivial⟩

theorem a87739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87739 ⟨trivial, a87738, trivial⟩

theorem a87740 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2193.g87740 ⟨trivial, a87739, trivial, trivial⟩

theorem a87741 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2193.g87741 ⟨trivial, trivial, trivial, trivial⟩

theorem a87742 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87742 ⟨trivial, a87741, trivial⟩

theorem a87743 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2193.g87743 ⟨trivial, a87742, trivial, a87740, trivial⟩

theorem a87744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2193.g87744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87745 ⟨trivial, a87744, trivial⟩

theorem a87746 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2193.g87746 ⟨trivial, a87745, trivial, trivial⟩

theorem a87747 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87747 ⟨trivial, a87746, trivial⟩

theorem a87748 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87748 ⟨trivial, a87747, trivial⟩

theorem a87749 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2193.g87749 ⟨trivial, trivial, a87748, trivial⟩

theorem a87750 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2193.g87750 ⟨trivial, trivial, trivial, trivial⟩

theorem a87751 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2193.g87751 ⟨trivial, trivial, a87750, trivial⟩

theorem a87752 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87752 ⟨trivial, a87751, trivial⟩

theorem a87753 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2193.g87753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87754 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2193.g87754 ⟨a87753, a87752, trivial, a87749, trivial, trivial, trivial, a87743, trivial⟩

theorem a87755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2193.g87755 ⟨a87754, a87737, trivial, trivial, a87733, trivial⟩

theorem a87756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2193.g87756 ⟨a87755, a87726, trivial⟩

theorem a87757 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2193.g87757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87758 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2193.g87758 ⟨a87757, trivial, trivial⟩

theorem a87759 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2193.g87759 ⟨trivial, a87758, trivial⟩

theorem a87760 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87760 ⟨trivial, a87759, trivial⟩

theorem a87761 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87761 ⟨trivial, a87760, trivial⟩

theorem a87762 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2194.g87762 ⟨a87761, a87756, trivial⟩

theorem a87763 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2194.g87763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87764 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2194.g87764 ⟨trivial, trivial, trivial, a87763, trivial⟩

theorem a87765 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2194.g87765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87766 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2194.g87766 ⟨a87765, a87764, trivial, trivial, trivial⟩

theorem a87767 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2194.g87767 ⟨a87766, trivial, trivial⟩

theorem a87768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2194.g87768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87769 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2194.g87769 ⟨a87768, a87767, trivial⟩

theorem a87770 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2194.g87770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87771 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2194.g87771 ⟨a87770, trivial, trivial⟩

theorem a87772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87772 ⟨trivial, a87771, trivial⟩

theorem a87773 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87773 ⟨trivial, a87772, trivial⟩

theorem a87774 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2194.g87774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87775 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2194.g87775 ⟨a87774, a87773, a87769, trivial⟩

theorem a87776 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2194.g87776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87777 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2194.g87777 ⟨trivial, trivial, trivial⟩

theorem a87778 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2194.g87778 ⟨trivial, trivial, a87777, trivial⟩

theorem a87779 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87779 ⟨trivial, trivial, trivial, trivial⟩

theorem a87780 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2194.g87780 ⟨trivial, trivial, trivial, a87779, trivial⟩

theorem a87781 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87781 ⟨trivial, trivial, trivial, trivial⟩

theorem a87782 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87782 ⟨trivial, a87781, trivial⟩

theorem a87783 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2194.g87783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2194.g87784 ⟨a87783, a87782, a87780, trivial, trivial, trivial⟩

theorem a87785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2194.g87785 ⟨a87784, trivial, trivial⟩

theorem a87786 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87786 ⟨trivial, trivial, trivial, trivial⟩

theorem a87787 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87787 ⟨trivial, a87786, trivial⟩

theorem a87788 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2194.g87788 ⟨trivial, a87787, trivial, trivial, trivial, trivial⟩

theorem a87789 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2194.g87789 ⟨a87788, a87785, trivial⟩

theorem a87790 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87790 ⟨trivial, trivial, trivial, trivial⟩

theorem a87791 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2194.g87791 ⟨trivial, trivial, a87790, trivial, trivial, trivial, trivial, trivial⟩

theorem a87792 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2194.g87792 ⟨a87791, trivial, trivial⟩

theorem a87793 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2194.g87793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2194.g87794 ⟨a87793, a87792, trivial⟩

theorem a87795 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87795 ⟨trivial, a87794, trivial⟩

theorem a87796 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87796 ⟨trivial, trivial, trivial, trivial⟩

theorem a87797 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87797 ⟨trivial, trivial, trivial, trivial⟩

theorem a87798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2194.g87798 ⟨trivial, trivial, trivial, trivial⟩

theorem a87799 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2194.g87799 ⟨trivial, a87798, trivial⟩

theorem a87800 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2195.g87800 ⟨trivial, a87799, a87797, trivial⟩

theorem a87801 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87801 ⟨trivial, a87800, trivial⟩

theorem a87802 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2195.g87802 ⟨trivial, a87801, trivial, trivial, trivial, a87796, trivial⟩

theorem a87803 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2195.g87803 ⟨a87802, a87795, a87789, trivial⟩

theorem a87804 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87804 ⟨trivial, a87803, trivial⟩

theorem a87805 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2195.g87805 ⟨trivial, trivial, trivial, trivial⟩

theorem a87806 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2195.g87806 ⟨trivial, trivial, trivial, a87805, trivial⟩

theorem a87807 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2195.g87807 ⟨trivial, trivial, trivial, trivial⟩

theorem a87808 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2195.g87808 ⟨trivial, trivial, trivial, trivial⟩

theorem a87809 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87809 ⟨trivial, a87808, trivial⟩

theorem a87810 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2195.g87810 ⟨trivial, a87809, a87807, trivial, trivial⟩

theorem a87811 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2195.g87811 ⟨trivial, trivial, trivial, trivial⟩

theorem a87812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2195.g87812 ⟨trivial, trivial, trivial, trivial⟩

theorem a87813 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87813 ⟨trivial, a87812, trivial⟩

theorem a87814 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2195.g87814 ⟨trivial, a87813, trivial, a87811, trivial⟩

theorem a87815 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87815 ⟨trivial, a87814, trivial⟩

theorem a87816 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2195.g87816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87817 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2195.g87817 ⟨a87816, a87815, trivial, a87810, trivial, trivial, trivial, trivial, a87806, trivial⟩

theorem a87818 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2195.g87818 ⟨a87817, a87804, a87778, a87776, trivial, trivial, a87775, trivial⟩

theorem a87819 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2195.g87819 ⟨a87818, a87762, a87664, trivial⟩

theorem a87820 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2195.g87820 ⟨trivial, trivial, trivial⟩

theorem a87821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2195.g87821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2195.g87822 ⟨a87821, trivial, trivial⟩

theorem a87823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87823 ⟨trivial, a87822, trivial⟩

theorem a87824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87824 ⟨trivial, a87823, trivial⟩

theorem a87825 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87825 ⟨trivial, a87824, trivial⟩

theorem a87826 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2195.g87826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87827 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2195.g87827 ⟨a87826, a87825, a87820, trivial⟩

theorem a87828 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87828 ⟨trivial, a87827, trivial⟩

theorem a87829 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2195.g87829 ⟨a87828, a87819, trivial⟩

theorem a87830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2195.g87830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87831 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2195.g87831 ⟨trivial, a87830, trivial, trivial⟩

theorem a87832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2195.g87832 ⟨a87831, trivial⟩

theorem a87833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2195.g87833 ⟨trivial, a87832, trivial⟩

theorem a87834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2195.g87834 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87835 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2195.g87835 ⟨a87834, a87833, trivial⟩

theorem a87836 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2195.g87836 ⟨trivial, trivial, trivial, trivial⟩

theorem a87837 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2195.g87837 ⟨trivial, trivial, trivial, a87836, trivial⟩

theorem a87838 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2195.g87838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87839 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2195.g87839 ⟨a87838, a87837, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
