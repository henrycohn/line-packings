module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1492
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1493
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1494
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1495
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0372

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a59680 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59680 ⟨trivial, a59679, trivial⟩

theorem a59681 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1492.g59681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59682 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1492.g59682 ⟨a59681, a59680, trivial, a59678, trivial⟩

theorem a59683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1492.g59683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1492.g59684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1492.g59685 ⟨a59684, a59683, trivial⟩

theorem a59686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1492.g59686 ⟨trivial, trivial, trivial, trivial⟩

theorem a59687 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1492.g59687 ⟨trivial, trivial, trivial, trivial, trivial, a59686, trivial⟩

theorem a59688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1492.g59688 ⟨a59687, a59685, trivial⟩

theorem a59689 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59689 ⟨trivial, a59688, trivial⟩

theorem a59690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1492.g59690 ⟨trivial, trivial, trivial⟩

theorem a59691 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1492.g59691 ⟨trivial, trivial, trivial, trivial⟩

theorem a59692 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59692 ⟨trivial, a59691, trivial⟩

theorem a59693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1492.g59693 ⟨trivial, a59692, trivial, trivial, trivial, a59690, trivial⟩

theorem a59694 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1492.g59694 ⟨a59693, a59689, trivial, trivial⟩

theorem a59695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1492.g59695 ⟨trivial, trivial, trivial⟩

theorem a59696 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59696 ⟨trivial, a59695, trivial⟩

theorem a59697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1492.g59697 ⟨trivial, a59696, trivial, trivial⟩

theorem a59698 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59698 ⟨trivial, a59697, trivial⟩

theorem a59699 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1492.g59699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59700 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1492.g59700 ⟨a59699, a59698, a59694, trivial⟩

theorem a59701 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59701 ⟨trivial, a59700, trivial⟩

theorem a59702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1492.g59702 ⟨trivial, trivial, trivial⟩

theorem a59703 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59703 ⟨trivial, a59702, trivial⟩

theorem a59704 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1492.g59704 ⟨trivial, a59703, trivial, trivial, trivial⟩

theorem a59705 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1492.g59705 ⟨trivial, trivial, trivial, trivial, a59704, trivial⟩

theorem a59706 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1492.g59706 ⟨trivial, trivial, trivial, trivial⟩

theorem a59707 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1492.g59707 ⟨trivial, trivial, trivial, trivial⟩

theorem a59708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1492.g59708 ⟨trivial, a59707, a59706, trivial⟩

theorem a59709 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59709 ⟨trivial, a59708, trivial⟩

theorem a59710 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1492.g59710 ⟨trivial, a59709, trivial, trivial, trivial⟩

theorem a59711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1492.g59711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59712 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1492.g59712 ⟨trivial, a59711, trivial⟩

theorem a59713 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1492.g59713 ⟨trivial, a59712, trivial, a59710, trivial⟩

theorem a59714 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1492.g59714 ⟨a59713, trivial⟩

theorem a59715 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1492.g59715 ⟨trivial, a59714, trivial, trivial, trivial, trivial, a59705, trivial⟩

theorem a59716 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1492.g59716 ⟨a59715, a59701, trivial, trivial, trivial, trivial, a59682, trivial⟩

theorem a59717 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1492.g59717 ⟨a59716, a59671, a59644, trivial, trivial, a59635, trivial⟩

theorem a59718 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1492.g59718 ⟨a59717, trivial, trivial, a59621, trivial⟩

theorem a59719 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1492.g59719 ⟨a59718, trivial, trivial⟩

theorem a59720 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1493.g59720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1493.g59721 ⟨a59720, trivial, trivial⟩

theorem a59722 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59722 ⟨trivial, a59721, trivial⟩

theorem a59723 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59723 ⟨trivial, a59722, trivial⟩

theorem a59724 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1493.g59724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59725 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 31 Block1493.g59725 ⟨a59724, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59726 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1493.g59726 ⟨a59725, trivial, trivial, a59723, trivial⟩

theorem a59727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1493.g59727 ⟨a59726, trivial, trivial⟩

theorem a59728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1493.g59728 ⟨trivial, trivial, trivial, trivial⟩

theorem a59729 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1493.g59729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59730 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1493.g59730 ⟨a59729, trivial, trivial, trivial, a59728, trivial⟩

theorem a59731 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1493.g59731 ⟨a59730, a59727, trivial⟩

theorem a59732 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59732 ⟨trivial, a59731, trivial⟩

theorem a59733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1493.g59733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59734 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1493.g59734 ⟨a59733, trivial, trivial⟩

theorem a59735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1493.g59735 ⟨trivial, trivial, a59734, trivial⟩

theorem a59736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1493.g59736 ⟨trivial, trivial, trivial⟩

theorem a59737 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1493.g59737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59738 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1493.g59738 ⟨a59737, trivial, trivial, trivial, a59736, trivial⟩

theorem a59739 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1493.g59739 ⟨a59738, trivial, trivial⟩

theorem a59740 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1493.g59740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59741 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1493.g59741 ⟨a59740, trivial, a59739, trivial⟩

theorem a59742 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59742 ⟨trivial, a59741, trivial⟩

theorem a59743 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1493.g59743 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59744 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1493.g59744 ⟨trivial, trivial, trivial, trivial⟩

theorem a59745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59745 ⟨trivial, a59744, trivial⟩

theorem a59746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1493.g59746 ⟨a59745, trivial⟩

theorem a59747 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1493.g59747 ⟨trivial, a59746, trivial, trivial⟩

theorem a59748 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59748 ⟨trivial, a59747, trivial⟩

theorem a59749 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59749 ⟨trivial, a59748, trivial⟩

theorem a59750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1493.g59750 ⟨trivial, trivial, trivial⟩

theorem a59751 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1493.g59751 ⟨trivial, a59750, trivial, trivial⟩

theorem a59752 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1493.g59752 ⟨trivial, trivial, trivial, a59751, trivial⟩

theorem a59753 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59753 ⟨trivial, a59752, trivial⟩

theorem a59754 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1493.g59754 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59755 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1493.g59755 ⟨trivial, a59754, trivial⟩

theorem a59756 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 767 Block1493.g59756 ⟨trivial, a59755, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59757 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 110 Block1493.g59757 ⟨a59756, a59753, trivial, trivial, a59749, trivial, trivial, trivial, a59743, trivial⟩

theorem a59758 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1493.g59758 ⟨a59757, a59742, trivial, trivial, trivial, a59735, trivial⟩

theorem a59759 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1493.g59759 ⟨a59758, a59732, trivial, trivial⟩

theorem a59760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1494.g59760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1494.g59761 ⟨a59760, trivial, trivial⟩

theorem a59762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1494.g59762 ⟨trivial, trivial, a59761, trivial⟩

theorem a59763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1494.g59763 ⟨trivial, trivial, trivial⟩

theorem a59764 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1494.g59764 ⟨trivial, trivial, trivial, trivial⟩

theorem a59765 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59765 ⟨trivial, a59764, trivial⟩

theorem a59766 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1494.g59766 ⟨trivial, a59765, trivial, trivial, a59763, trivial⟩

theorem a59767 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1494.g59767 ⟨a59766, trivial, trivial⟩

theorem a59768 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1494.g59768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59769 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1494.g59769 ⟨a59768, a59767, trivial⟩

theorem a59770 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59770 ⟨trivial, a59769, trivial⟩

theorem a59771 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1494.g59771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59772 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1494.g59772 ⟨trivial, trivial, trivial, trivial⟩

theorem a59773 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1494.g59773 ⟨trivial, trivial, a59772, trivial⟩

theorem a59774 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59774 ⟨trivial, a59773, trivial⟩

theorem a59775 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1494.g59775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59776 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59776 ⟨trivial, a59775, trivial⟩

theorem a59777 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1494.g59777 ⟨trivial, a59776, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59778 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1494.g59778 ⟨a59777, a59774, trivial, trivial, trivial, trivial, trivial, a59771, trivial⟩

theorem a59779 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1494.g59779 ⟨a59778, a59770, trivial, trivial, a59762, trivial⟩

theorem a59780 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1494.g59780 ⟨a59779, trivial, trivial⟩

theorem a59781 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59781 ⟨trivial, a59780, trivial⟩

theorem a59782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1494.g59782 ⟨trivial, trivial, trivial⟩

theorem a59783 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1494.g59783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1494.g59784 ⟨a59783, trivial, trivial, trivial, a59782, trivial⟩

theorem a59785 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1494.g59785 ⟨a59784, trivial, trivial⟩

theorem a59786 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1494.g59786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59787 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1494.g59787 ⟨a59786, trivial, a59785, trivial⟩

theorem a59788 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59788 ⟨trivial, a59787, trivial⟩

theorem a59789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1494.g59789 ⟨trivial, trivial, trivial⟩

theorem a59790 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1494.g59790 ⟨trivial, a59789, trivial, trivial⟩

theorem a59791 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1494.g59791 ⟨trivial, trivial, trivial, a59790, trivial⟩

theorem a59792 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59792 ⟨trivial, a59791, trivial⟩

theorem a59793 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1494.g59793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59794 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1494.g59794 ⟨a59793, a59792, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59795 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1494.g59795 ⟨a59794, a59788, trivial, trivial, trivial⟩

theorem a59796 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1494.g59796 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1494.g59797 ⟨a59796, trivial, trivial, trivial, trivial, trivial⟩

theorem a59798 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1494.g59798 ⟨a59797, trivial, trivial⟩

theorem a59799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1494.g59799 ⟨trivial, a59798, trivial⟩

theorem a59800 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59800 ⟨trivial, a59799, trivial⟩

theorem a59801 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1495.g59801 ⟨trivial, trivial, trivial, trivial⟩

theorem a59802 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1495.g59802 ⟨trivial, trivial, a59801, trivial⟩

theorem a59803 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59803 ⟨trivial, a59802, trivial⟩

theorem a59804 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1495.g59804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59805 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1495.g59805 ⟨a59804, a59803, trivial, trivial, trivial, trivial, trivial⟩

theorem a59806 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1495.g59806 ⟨a59805, a59800, trivial, trivial⟩

theorem a59807 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59807 ⟨trivial, a59806, trivial⟩

theorem a59808 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1495.g59808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59809 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59809 ⟨trivial, a59808, trivial⟩

theorem a59810 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1495.g59810 ⟨trivial, a59809, trivial, trivial, trivial, trivial⟩

theorem a59811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1495.g59811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59812 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1495.g59812 ⟨a59811, trivial, trivial⟩

theorem a59813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1495.g59813 ⟨trivial, trivial, a59812, trivial⟩

theorem a59814 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59814 ⟨trivial, a59813, trivial⟩

theorem a59815 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1495.g59815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59816 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1495.g59816 ⟨a59815, a59814, trivial, trivial, trivial⟩

theorem a59817 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59817 ⟨trivial, a59816, trivial⟩

theorem a59818 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1495.g59818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59819 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1495.g59819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59820 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59820 ⟨trivial, a59819, trivial⟩

theorem a59821 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1495.g59821 ⟨trivial, a59820, trivial, trivial, trivial, trivial⟩

theorem a59822 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59822 ⟨trivial, a59821, trivial⟩

theorem a59823 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1495.g59823 ⟨trivial, a59822, trivial, trivial, trivial, trivial, trivial, a59818, trivial⟩

theorem a59824 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1495.g59824 ⟨a59823, a59817, trivial, trivial, trivial, trivial, trivial, a59810, trivial⟩

theorem a59825 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1495.g59825 ⟨a59824, a59807, trivial, trivial, trivial, trivial, a59795, trivial⟩

theorem a59826 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1495.g59826 ⟨a59825, a59781, trivial, trivial, a59759, trivial⟩

theorem a59827 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1495.g59827 ⟨a59826, a59719, trivial⟩

theorem a59828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1495.g59828 ⟨trivial, trivial, trivial⟩

theorem a59829 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59829 ⟨trivial, a59828, trivial⟩

theorem a59830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59830 ⟨trivial, a59829, trivial⟩

theorem a59831 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1495.g59831 ⟨trivial, trivial, trivial, trivial⟩

theorem a59832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59832 ⟨trivial, a59831, trivial⟩

theorem a59833 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1495.g59833 ⟨a59832, trivial⟩

theorem a59834 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59834 ⟨trivial, a59833, trivial⟩

theorem a59835 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1495.g59835 ⟨trivial, a59834, trivial⟩

theorem a59836 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1495.g59836 ⟨trivial, trivial, trivial⟩

theorem a59837 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1495.g59837 ⟨a59836, trivial⟩

theorem a59838 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1495.g59838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59839 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 7 Block1495.g59839 ⟨a59838, a59837, a59835, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
