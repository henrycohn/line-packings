module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0992
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0993
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0994
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0995
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0247

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a39680 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39680 ⟨trivial, a39679, trivial⟩

theorem a39681 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0992.g39681 ⟨trivial, trivial, trivial, trivial⟩

theorem a39682 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39682 ⟨trivial, a39681, trivial⟩

theorem a39683 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0992.g39683 ⟨trivial, a39682, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39684 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0992.g39684 ⟨a39683, a39680, trivial, trivial⟩

theorem a39685 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39685 ⟨trivial, a39684, trivial⟩

theorem a39686 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0992.g39686 ⟨trivial, a39685, a39676, trivial⟩

theorem a39687 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0992.g39687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39688 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0992.g39688 ⟨a39687, trivial, trivial⟩

theorem a39689 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39689 ⟨trivial, a39688, trivial⟩

theorem a39690 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0992.g39690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39691 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39691 ⟨trivial, a39690, trivial⟩

theorem a39692 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0992.g39692 ⟨trivial, a39691, trivial, trivial⟩

theorem a39693 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0992.g39693 ⟨trivial, trivial, a39692, trivial, trivial, trivial, trivial, trivial⟩

theorem a39694 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0992.g39694 ⟨a39693, a39689, a39686, trivial, trivial, a39673, trivial⟩

theorem a39695 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0992.g39695 ⟨a39694, a39669, trivial⟩

theorem a39696 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0992.g39696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0992.g39697 ⟨a39696, trivial, trivial⟩

theorem a39698 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0992.g39698 ⟨trivial, trivial, trivial⟩

theorem a39699 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0992.g39699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39700 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0992.g39700 ⟨a39699, trivial, trivial, trivial⟩

theorem a39701 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0992.g39701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39702 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0992.g39702 ⟨a39701, a39700, trivial⟩

theorem a39703 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39703 ⟨trivial, a39702, trivial⟩

theorem a39704 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39704 ⟨trivial, a39703, trivial⟩

theorem a39705 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0992.g39705 ⟨trivial, trivial, trivial, trivial⟩

theorem a39706 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0992.g39706 ⟨trivial, trivial, trivial, trivial⟩

theorem a39707 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39707 ⟨trivial, a39706, trivial⟩

theorem a39708 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39708 ⟨trivial, a39707, trivial⟩

theorem a39709 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block0992.g39709 ⟨trivial, trivial, a39708, trivial, trivial, trivial, trivial, a39705, trivial⟩

theorem a39710 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0992.g39710 ⟨a39709, a39704, a39698, trivial, trivial, a39697, trivial⟩

theorem a39711 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0992.g39711 ⟨a39710, trivial, trivial⟩

theorem a39712 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0992.g39712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0992.g39713 ⟨a39712, trivial, trivial⟩

theorem a39714 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39714 ⟨trivial, a39713, trivial⟩

theorem a39715 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0992.g39715 ⟨trivial, trivial, trivial, trivial⟩

theorem a39716 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0992.g39716 ⟨trivial, a39715, trivial⟩

theorem a39717 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0992.g39717 ⟨trivial, a39716, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0992.g39718 ⟨a39717, a39714, trivial, trivial⟩

theorem a39719 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0992.g39719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0993.g39720 ⟨a39719, trivial, trivial⟩

theorem a39721 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39721 ⟨trivial, a39720, trivial⟩

theorem a39722 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39723 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0993.g39723 ⟨a39722, a39721, trivial, trivial⟩

theorem a39724 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39724 ⟨trivial, a39723, trivial⟩

theorem a39725 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39725 ⟨trivial, a39724, trivial⟩

theorem a39726 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39727 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0993.g39727 ⟨a39726, trivial, trivial⟩

theorem a39728 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0993.g39728 ⟨a39727, trivial⟩

theorem a39729 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0993.g39729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39730 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0993.g39730 ⟨a39729, a39728, a39725, trivial, trivial, a39718, trivial⟩

theorem a39731 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0993.g39731 ⟨a39730, a39711, trivial⟩

theorem a39732 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39732 ⟨trivial, a39731, trivial⟩

theorem a39733 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0993.g39733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39734 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0993.g39734 ⟨trivial, trivial, trivial⟩

theorem a39735 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39735 ⟨trivial, a39734, trivial⟩

theorem a39736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block0993.g39736 ⟨trivial, a39735, a39733, trivial, trivial, trivial, trivial, trivial⟩

theorem a39737 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0993.g39737 ⟨a39736, trivial, trivial⟩

theorem a39738 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39739 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0993.g39739 ⟨a39738, trivial, trivial⟩

theorem a39740 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39740 ⟨trivial, a39739, trivial⟩

theorem a39741 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0993.g39741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39742 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0993.g39742 ⟨a39741, a39740, a39737, trivial⟩

theorem a39743 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0993.g39743 ⟨trivial, trivial, trivial, trivial⟩

theorem a39744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0993.g39744 ⟨trivial, trivial, trivial, trivial⟩

theorem a39745 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39745 ⟨trivial, a39744, trivial⟩

theorem a39746 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0993.g39746 ⟨trivial, a39745, a39743, trivial⟩

theorem a39747 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0993.g39748 ⟨a39747, trivial, trivial⟩

theorem a39749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39749 ⟨trivial, a39748, trivial⟩

theorem a39750 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39751 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0993.g39751 ⟨a39750, a39749, trivial, trivial⟩

theorem a39752 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0993.g39753 ⟨a39752, trivial, trivial⟩

theorem a39754 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39754 ⟨trivial, a39753, trivial⟩

theorem a39755 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0993.g39755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0993.g39756 ⟨a39755, a39754, trivial, trivial⟩

theorem a39757 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0993.g39757 ⟨trivial, a39756, trivial⟩

theorem a39758 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0993.g39758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39759 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0993.g39759 ⟨a39758, a39757, a39751, trivial⟩

theorem a39760 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39760 ⟨trivial, a39759, trivial⟩

theorem a39761 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0994.g39761 ⟨trivial, a39760, a39746, trivial⟩

theorem a39762 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0994.g39762 ⟨trivial, trivial, trivial⟩

theorem a39763 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39763 ⟨trivial, a39762, trivial⟩

theorem a39764 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0994.g39764 ⟨trivial, a39763, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39765 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0994.g39765 ⟨a39764, trivial, trivial⟩

theorem a39766 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0994.g39766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0994.g39767 ⟨a39766, trivial, trivial⟩

theorem a39768 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39768 ⟨trivial, a39767, trivial⟩

theorem a39769 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0994.g39769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39770 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0994.g39770 ⟨a39769, a39768, a39765, trivial⟩

theorem a39771 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39771 ⟨trivial, a39770, trivial⟩

theorem a39772 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0994.g39772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39773 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0994.g39773 ⟨trivial, trivial, trivial, trivial⟩

theorem a39774 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0994.g39774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39775 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0994.g39775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39776 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39776 ⟨trivial, a39775, trivial⟩

theorem a39777 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0994.g39777 ⟨trivial, a39776, trivial, a39774, trivial⟩

theorem a39778 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39778 ⟨trivial, a39777, trivial⟩

theorem a39779 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0994.g39779 ⟨trivial, a39778, trivial, trivial⟩

theorem a39780 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0994.g39780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39781 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39781 ⟨trivial, a39780, trivial⟩

theorem a39782 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0994.g39782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39783 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0994.g39783 ⟨a39782, a39781, a39779, a39773, trivial, trivial, trivial, a39772, trivial⟩

theorem a39784 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0994.g39784 ⟨a39783, a39771, a39761, trivial, trivial, a39742, trivial⟩

theorem a39785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0994.g39785 ⟨a39784, a39732, a39695, trivial⟩

theorem a39786 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0994.g39786 ⟨trivial, trivial, trivial⟩

theorem a39787 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0994.g39787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39788 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0994.g39788 ⟨a39787, trivial, a39786, trivial⟩

theorem a39789 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0994.g39789 ⟨trivial, a39788, trivial⟩

theorem a39790 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0994.g39790 ⟨a39789, a39785, trivial⟩

theorem a39791 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0994.g39791 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0994.g39792 ⟨trivial, a39791, trivial, trivial, trivial⟩

theorem a39793 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0994.g39793 ⟨a39792, trivial, trivial⟩

theorem a39794 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0994.g39794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39795 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0994.g39795 ⟨a39794, a39793, trivial⟩

theorem a39796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0994.g39796 ⟨trivial, trivial, trivial⟩

theorem a39797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0994.g39797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39798 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0994.g39798 ⟨a39797, trivial, trivial⟩

theorem a39799 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0994.g39799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39800 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0995.g39800 ⟨a39799, a39798, trivial⟩

theorem a39801 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0995.g39801 ⟨trivial, a39800, trivial⟩

theorem a39802 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0995.g39802 ⟨trivial, a39801, trivial, a39796, trivial⟩

theorem a39803 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0995.g39803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39804 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0995.g39804 ⟨trivial, trivial, a39803, trivial⟩

theorem a39805 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0995.g39805 ⟨trivial, a39804, trivial, trivial, trivial, trivial, trivial⟩

theorem a39806 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0995.g39806 ⟨a39805, trivial, trivial⟩

theorem a39807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39807 ⟨trivial, trivial, trivial, trivial⟩

theorem a39808 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0995.g39808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39809 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 118 Block0995.g39809 ⟨trivial, trivial, trivial, a39808, trivial, trivial, a39807, trivial⟩

theorem a39810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0995.g39810 ⟨a39809, a39806, trivial⟩

theorem a39811 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0995.g39811 ⟨trivial, a39810, trivial⟩

theorem a39812 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0995.g39812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39813 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block0995.g39813 ⟨trivial, trivial, trivial, a39812, trivial, trivial⟩

theorem a39814 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39814 ⟨trivial, trivial, trivial, trivial⟩

theorem a39815 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0995.g39815 ⟨trivial, a39814, trivial⟩

theorem a39816 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 183 Block0995.g39816 ⟨trivial, a39815, trivial, trivial, a39813, trivial, trivial, trivial, trivial⟩

theorem a39817 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0995.g39817 ⟨a39816, a39811, a39802, a39795, trivial⟩

theorem a39818 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0995.g39818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39819 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39819 ⟨trivial, trivial, trivial, trivial⟩

theorem a39820 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39820 ⟨trivial, trivial, trivial, trivial⟩

theorem a39821 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0995.g39821 ⟨trivial, a39820, trivial⟩

theorem a39822 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0995.g39822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39823 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0995.g39823 ⟨a39822, a39821, a39819, trivial⟩

theorem a39824 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0995.g39824 ⟨trivial, trivial, a39823, trivial⟩

theorem a39825 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0995.g39825 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39826 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0995.g39826 ⟨a39825, trivial, trivial⟩

theorem a39827 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0995.g39827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39828 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0995.g39828 ⟨a39827, trivial, trivial⟩

theorem a39829 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0995.g39829 ⟨trivial, a39828, trivial⟩

theorem a39830 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39830 ⟨trivial, trivial, trivial, trivial⟩

theorem a39831 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0995.g39831 ⟨trivial, a39830, trivial⟩

theorem a39832 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0995.g39832 ⟨trivial, a39831, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39833 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0995.g39833 ⟨a39832, a39829, a39826, trivial⟩

theorem a39834 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39834 ⟨trivial, trivial, trivial, trivial⟩

theorem a39835 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0995.g39835 ⟨trivial, trivial, trivial, trivial⟩

theorem a39836 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0995.g39836 ⟨trivial, trivial, a39835, trivial⟩

theorem a39837 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0995.g39837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39838 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 47 Block0995.g39838 ⟨a39837, trivial, a39836, trivial, trivial, trivial, trivial, trivial⟩

theorem a39839 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0995.g39839 ⟨a39838, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
