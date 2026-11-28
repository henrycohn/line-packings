module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2492
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2493
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2494
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2495
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0622

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a99680 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99680 ⟨trivial, a99679, trivial⟩

theorem a99681 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99681 ⟨trivial, a99680, trivial⟩

theorem a99682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2492.g99682 ⟨trivial, trivial, trivial⟩

theorem a99683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2492.g99683 ⟨trivial, a99682, trivial, trivial⟩

theorem a99684 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99684 ⟨trivial, a99683, trivial⟩

theorem a99685 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99685 ⟨trivial, a99684, trivial⟩

theorem a99686 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99686 ⟨trivial, a99685, trivial⟩

theorem a99687 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2492.g99687 ⟨trivial, a99686, trivial, a99681, trivial⟩

theorem a99688 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2492.g99688 ⟨trivial, trivial, trivial⟩

theorem a99689 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99689 ⟨trivial, a99688, trivial⟩

theorem a99690 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2492.g99690 ⟨trivial, a99689, a99687, trivial, trivial⟩

theorem a99691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2492.g99691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99692 ⟨trivial, a99691, trivial⟩

theorem a99693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2492.g99693 ⟨trivial, a99692, trivial, trivial⟩

theorem a99694 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99694 ⟨trivial, a99693, trivial⟩

theorem a99695 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2492.g99695 ⟨trivial, trivial, a99694, trivial⟩

theorem a99696 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2492.g99696 ⟨trivial, trivial, trivial, trivial⟩

theorem a99697 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99697 ⟨trivial, a99696, trivial⟩

theorem a99698 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2492.g99698 ⟨trivial, a99697, trivial, trivial, trivial⟩

theorem a99699 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2492.g99699 ⟨trivial, trivial, trivial, a99698, trivial, trivial⟩

theorem a99700 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2492.g99700 ⟨trivial, trivial, trivial⟩

theorem a99701 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99701 ⟨trivial, a99700, trivial⟩

theorem a99702 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99702 ⟨trivial, a99701, trivial⟩

theorem a99703 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2492.g99703 ⟨trivial, a99702, trivial, trivial, trivial⟩

theorem a99704 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2492.g99704 ⟨trivial, trivial, trivial⟩

theorem a99705 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2492.g99705 ⟨trivial, a99704, trivial, trivial⟩

theorem a99706 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99706 ⟨trivial, a99705, trivial⟩

theorem a99707 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99707 ⟨trivial, a99706, trivial⟩

theorem a99708 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99708 ⟨trivial, a99707, trivial⟩

theorem a99709 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2492.g99709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99710 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2492.g99710 ⟨a99709, a99708, a99703, a99699, trivial, trivial, trivial, a99695, trivial⟩

theorem a99711 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2492.g99711 ⟨a99710, a99690, a99678, trivial⟩

theorem a99712 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2492.g99712 ⟨trivial, trivial, trivial, trivial⟩

theorem a99713 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99713 ⟨trivial, a99712, trivial⟩

theorem a99714 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2492.g99714 ⟨a99713, a99711, trivial⟩

theorem a99715 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2492.g99715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99716 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2492.g99716 ⟨trivial, trivial, trivial⟩

theorem a99717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99717 ⟨trivial, a99716, trivial⟩

theorem a99718 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2492.g99718 ⟨trivial, a99717, trivial⟩

theorem a99719 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2492.g99719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99720 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2493.g99720 ⟨a99719, a99718, a99715, trivial, trivial⟩

theorem a99721 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2493.g99721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99722 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99722 ⟨trivial, a99721, trivial⟩

theorem a99723 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2493.g99723 ⟨trivial, a99722, trivial, trivial, trivial⟩

theorem a99724 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2493.g99724 ⟨trivial, trivial, trivial, a99723, trivial, trivial⟩

theorem a99725 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2493.g99725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99726 : GoodAt (mkPar 12 5) tab12 [2, 6, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99726 ⟨trivial, a99725, trivial⟩

theorem a99727 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2493.g99727 ⟨trivial, a99726, trivial, trivial, trivial⟩

theorem a99728 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2493.g99728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2493.g99729 ⟨trivial, trivial, trivial, trivial⟩

theorem a99730 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99730 ⟨trivial, a99729, trivial⟩

theorem a99731 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99731 ⟨trivial, a99730, trivial⟩

theorem a99732 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99732 ⟨trivial, a99731, trivial⟩

theorem a99733 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2493.g99733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99734 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2493.g99734 ⟨a99733, a99732, a99728, trivial, trivial⟩

theorem a99735 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99735 ⟨trivial, a99734, trivial⟩

theorem a99736 : GoodAt (mkPar 12 5) tab12 [9, 5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block2493.g99736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99737 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2493.g99737 ⟨a99736, a99735, trivial, a99727, a99724, trivial, trivial, trivial, trivial, a99720, trivial⟩

theorem a99738 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2493.g99738 ⟨a99737, a99714, a99669, a99641, a99632, a99631, trivial⟩

theorem a99739 : GoodAt (mkPar 12 5) tab12 [4, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2493.g99739 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99740 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2493.g99740 ⟨trivial, trivial, trivial, trivial⟩

theorem a99741 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2493.g99741 ⟨trivial, trivial, trivial, a99740, trivial⟩

theorem a99742 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2493.g99742 ⟨trivial, trivial, trivial, trivial⟩

theorem a99743 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2493.g99743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99744 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2493.g99744 ⟨a99743, trivial, trivial, a99742, trivial⟩

theorem a99745 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2493.g99745 ⟨trivial, trivial, a99744, trivial⟩

theorem a99746 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2493.g99746 ⟨trivial, trivial, trivial, trivial⟩

theorem a99747 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2493.g99747 ⟨trivial, trivial, trivial, a99746, trivial⟩

theorem a99748 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99748 ⟨trivial, a99747, trivial⟩

theorem a99749 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2493.g99749 ⟨trivial, a99748, a99745, a99741, trivial⟩

theorem a99750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2493.g99750 ⟨trivial, trivial, trivial, trivial⟩

theorem a99751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99751 ⟨trivial, a99750, trivial⟩

theorem a99752 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99752 ⟨trivial, a99751, trivial⟩

theorem a99753 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2493.g99753 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99754 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2493.g99754 ⟨a99753, a99752, trivial⟩

theorem a99755 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99755 ⟨trivial, a99754, trivial⟩

theorem a99756 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2493.g99756 ⟨trivial, trivial, trivial, trivial⟩

theorem a99757 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2493.g99757 ⟨trivial, a99756, trivial⟩

theorem a99758 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2493.g99758 ⟨trivial, a99757, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99759 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2493.g99759 ⟨a99758, a99755, trivial, trivial⟩

theorem a99760 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2494.g99760 ⟨trivial, trivial, trivial⟩

theorem a99761 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99761 ⟨trivial, a99760, trivial⟩

theorem a99762 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2494.g99762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99763 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2494.g99763 ⟨a99762, a99761, trivial, trivial⟩

theorem a99764 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99764 ⟨trivial, a99763, trivial⟩

theorem a99765 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2494.g99765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99766 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2494.g99766 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99767 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99767 ⟨trivial, a99766, trivial⟩

theorem a99768 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2494.g99768 ⟨trivial, a99767, trivial, trivial, trivial, trivial, trivial, a99765, trivial⟩

theorem a99769 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2494.g99769 ⟨a99768, a99764, trivial, trivial, a99759, trivial⟩

theorem a99770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2494.g99770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99771 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99771 ⟨trivial, a99770, trivial⟩

theorem a99772 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2494.g99772 ⟨a99771, trivial⟩

theorem a99773 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2494.g99773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99774 : GoodAt (mkPar 12 5) tab12 [2, 6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2494.g99774 ⟨trivial, trivial, a99773, trivial⟩

theorem a99775 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2494.g99775 ⟨a99774, a99772, a99769, trivial⟩

theorem a99776 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2494.g99776 ⟨trivial, trivial, trivial⟩

theorem a99777 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99777 ⟨trivial, a99776, trivial⟩

theorem a99778 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2494.g99778 ⟨trivial, a99777, trivial, trivial, trivial⟩

theorem a99779 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2494.g99779 ⟨a99778, trivial, trivial⟩

theorem a99780 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2494.g99780 ⟨trivial, trivial, trivial⟩

theorem a99781 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99781 ⟨trivial, a99780, trivial⟩

theorem a99782 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2494.g99782 ⟨trivial, trivial, a99781, trivial⟩

theorem a99783 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2494.g99783 ⟨trivial, trivial, trivial⟩

theorem a99784 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99784 ⟨trivial, a99783, trivial⟩

theorem a99785 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99785 ⟨trivial, a99784, trivial⟩

theorem a99786 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2494.g99786 ⟨trivial, a99785, a99782, trivial, trivial⟩

theorem a99787 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2494.g99787 ⟨trivial, trivial, trivial, trivial⟩

theorem a99788 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2494.g99788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99789 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2494.g99789 ⟨a99788, trivial, trivial, trivial, trivial⟩

theorem a99790 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2494.g99790 ⟨a99789, trivial⟩

theorem a99791 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99791 ⟨trivial, a99790, trivial⟩

theorem a99792 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99792 ⟨trivial, a99791, trivial⟩

theorem a99793 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2494.g99793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99794 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2494.g99794 ⟨a99793, trivial⟩

theorem a99795 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99795 ⟨trivial, a99794, trivial⟩

theorem a99796 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2494.g99796 ⟨trivial, a99795, trivial, trivial, trivial, trivial⟩

theorem a99797 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2494.g99797 ⟨a99796, a99792, a99787, trivial, trivial⟩

theorem a99798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2494.g99798 ⟨trivial, trivial, trivial, trivial⟩

theorem a99799 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2494.g99799 ⟨trivial, a99798, trivial⟩

theorem a99800 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2495.g99800 ⟨trivial, trivial, trivial, trivial⟩

theorem a99801 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2495.g99801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99802 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2495.g99802 ⟨a99801, trivial⟩

theorem a99803 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99803 ⟨trivial, a99802, trivial⟩

theorem a99804 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2495.g99804 ⟨trivial, a99803, trivial, trivial⟩

theorem a99805 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2495.g99805 ⟨trivial, a99804, a99800, trivial, trivial, trivial⟩

theorem a99806 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2495.g99806 ⟨a99805, a99799, a99797, trivial⟩

theorem a99807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2495.g99807 ⟨trivial, trivial, trivial, trivial⟩

theorem a99808 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2495.g99808 ⟨trivial, trivial, trivial⟩

theorem a99809 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2495.g99809 ⟨trivial, a99808, trivial, trivial, trivial⟩

theorem a99810 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2495.g99810 ⟨trivial, trivial, a99809, trivial⟩

theorem a99811 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2495.g99811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99812 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2495.g99812 ⟨a99811, a99810, trivial, trivial, a99807, trivial⟩

theorem a99813 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2495.g99813 ⟨a99812, a99806, trivial⟩

theorem a99814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2495.g99814 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99815 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2495.g99815 ⟨trivial, trivial, a99814, trivial⟩

theorem a99816 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2495.g99816 ⟨trivial, trivial, a99815, trivial⟩

theorem a99817 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2495.g99817 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99818 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99818 ⟨trivial, a99817, trivial⟩

theorem a99819 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99819 ⟨trivial, a99818, trivial⟩

theorem a99820 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99820 ⟨trivial, a99819, trivial⟩

theorem a99821 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2495.g99821 ⟨trivial, trivial, a99820, trivial, trivial⟩

theorem a99822 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2495.g99822 ⟨trivial, trivial, trivial, trivial⟩

theorem a99823 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99823 ⟨trivial, a99822, trivial⟩

theorem a99824 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99824 ⟨trivial, a99823, trivial⟩

theorem a99825 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2495.g99825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99826 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2495.g99826 ⟨a99825, a99824, a99821, trivial, trivial, a99816, trivial⟩

theorem a99827 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2495.g99827 ⟨a99826, a99813, trivial⟩

theorem a99828 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2495.g99828 ⟨trivial, trivial, trivial⟩

theorem a99829 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99829 ⟨trivial, a99828, trivial⟩

theorem a99830 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99830 ⟨trivial, a99829, trivial⟩

theorem a99831 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2495.g99831 ⟨a99830, a99827, trivial⟩

theorem a99832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2495.g99832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2495.g99833 ⟨trivial, trivial, a99832, trivial⟩

theorem a99834 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99834 ⟨trivial, a99833, trivial⟩

theorem a99835 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99835 ⟨trivial, a99834, trivial⟩

theorem a99836 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2495.g99836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99837 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2495.g99837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99838 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2495.g99838 ⟨trivial, trivial, a99837, trivial⟩

theorem a99839 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 7, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2495.g99839 ⟨trivial, a99838, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
