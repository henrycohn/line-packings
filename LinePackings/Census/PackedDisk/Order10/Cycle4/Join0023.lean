module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0092
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0093
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0094
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0095
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0021
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0022

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a3680 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3680 ⟨trivial, trivial, trivial, trivial⟩

theorem a3681 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3681 ⟨trivial, a3680, trivial⟩

theorem a3682 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0092.g3682 ⟨trivial, a3681, trivial, trivial, trivial⟩

theorem a3683 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0092.g3683 ⟨trivial, trivial, trivial, trivial, trivial, a3682, trivial⟩

theorem a3684 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0092.g3684 ⟨a3683, a3679, trivial⟩

theorem a3685 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3685 ⟨trivial, a3684, trivial⟩

theorem a3686 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3686 ⟨trivial, trivial, trivial, trivial⟩

theorem a3687 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0092.g3687 ⟨trivial, trivial, a3686, trivial⟩

theorem a3688 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0092.g3688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3689 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3689 ⟨trivial, trivial, trivial, trivial⟩

theorem a3690 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3690 ⟨trivial, a3689, trivial⟩

theorem a3691 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0092.g3691 ⟨trivial, a3690, trivial, trivial, trivial⟩

theorem a3692 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0092.g3692 ⟨trivial, trivial, a3691, trivial⟩

theorem a3693 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3693 ⟨trivial, a3692, trivial⟩

theorem a3694 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0092.g3694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3695 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0092.g3695 ⟨a3694, a3693, trivial, a3688, trivial, trivial, trivial, a3687, trivial⟩

theorem a3696 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0092.g3696 ⟨a3695, a3685, trivial, trivial⟩

theorem a3697 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3697 ⟨trivial, trivial, trivial, trivial⟩

theorem a3698 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3698 ⟨trivial, a3697, trivial⟩

theorem a3699 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0092.g3699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3700 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0092.g3700 ⟨a3699, a3698, trivial, trivial, trivial⟩

theorem a3701 : GoodAt (mkPar 10 4) tab10 [2, 2, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3701 ⟨trivial, trivial, trivial, trivial⟩

theorem a3702 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0092.g3702 ⟨a3701, trivial, a3700, trivial⟩

theorem a3703 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0092.g3703 ⟨trivial, trivial, trivial⟩

theorem a3704 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0092.g3704 ⟨trivial, trivial, a3703, trivial⟩

theorem a3705 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3705 ⟨trivial, trivial, trivial, trivial⟩

theorem a3706 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0092.g3706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3707 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0092.g3707 ⟨trivial, trivial, a3706, trivial⟩

theorem a3708 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0092.g3708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3707, trivial⟩

theorem a3709 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0092.g3709 ⟨a3708, a3705, trivial, trivial, trivial⟩

theorem a3710 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3710 ⟨trivial, trivial, trivial, trivial⟩

theorem a3711 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3711 ⟨trivial, a3710, trivial⟩

theorem a3712 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0092.g3712 ⟨trivial, a3711, trivial, trivial, trivial, trivial⟩

theorem a3713 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0092.g3713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3714 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3714 ⟨trivial, a3713, trivial⟩

theorem a3715 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0092.g3715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3716 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0092.g3716 ⟨a3715, a3714, trivial, trivial, trivial, trivial, a3712, trivial⟩

theorem a3717 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0092.g3717 ⟨a3716, trivial, a3709, trivial⟩

theorem a3718 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3718 ⟨trivial, a3717, trivial⟩

theorem a3719 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0092.g3719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3720 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0093.g3720 ⟨trivial, trivial, trivial, a3719, trivial⟩

theorem a3721 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0093.g3721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3722 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0093.g3722 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3723 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3723 ⟨trivial, a3722, trivial⟩

theorem a3724 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0093.g3724 ⟨trivial, a3723, trivial, a3721, trivial⟩

theorem a3725 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3725 ⟨trivial, a3724, trivial⟩

theorem a3726 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0093.g3726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3727 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0093.g3727 ⟨a3726, a3725, trivial, trivial, trivial, trivial, trivial, a3720, trivial⟩

theorem a3728 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0093.g3728 ⟨a3727, a3718, a3704, trivial, trivial⟩

theorem a3729 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0093.g3729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3730 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3730 ⟨trivial, a3729, trivial⟩

theorem a3731 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3731 ⟨a3730, a3728, trivial⟩

theorem a3732 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0093.g3732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3733 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0093.g3733 ⟨trivial, trivial, a3732, trivial⟩

theorem a3734 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3734 ⟨trivial, a3733, trivial⟩

theorem a3735 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0093.g3735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3736 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0093.g3736 ⟨a3735, a3734, trivial, trivial, trivial⟩

theorem a3737 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0093.g3737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3738 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0093.g3738 ⟨trivial, trivial, a3737, trivial⟩

theorem a3739 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0093.g3739 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3740 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0093.g3740 ⟨trivial, trivial, trivial, trivial⟩

theorem a3741 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0093.g3741 ⟨trivial, trivial, a3740, a3739, trivial⟩

theorem a3742 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3742 ⟨trivial, a3741, trivial⟩

theorem a3743 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0093.g3743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3744 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0093.g3744 ⟨a3743, a3742, trivial, trivial, trivial, trivial⟩

theorem a3745 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3745 ⟨trivial, a3744, trivial⟩

theorem a3746 : GoodAt (mkPar 10 4) tab10 [4, 4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0093.g3746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3747 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0093.g3747 ⟨a3746, a3745, a3738, trivial, a3736, trivial⟩

theorem a3748 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0093.g3748 ⟨a3747, a3731, a3702, trivial, a3696, trivial⟩

theorem a3749 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0093.g3749 ⟨a3748, a3673, trivial, a3584, trivial⟩

theorem a3750 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3750 ⟨a3749, a3513, trivial⟩

theorem a3751 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0093.g3751 ⟨trivial, trivial, trivial⟩

theorem a3752 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0093.g3752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3753 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0093.g3753 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3754 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0093.g3754 ⟨a3753, trivial, trivial, a3752, trivial⟩

theorem a3755 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0093.g3755 ⟨a3754, a3751, trivial, trivial⟩

theorem a3756 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0093.g3756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3757 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3757 ⟨trivial, a3756, trivial⟩

theorem a3758 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0093.g3758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3759 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0093.g3759 ⟨trivial, trivial, trivial, trivial, a3758, trivial⟩

theorem a3760 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0094.g3760 ⟨a3759, a3757, trivial, trivial, trivial⟩

theorem a3761 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0094.g3761 ⟨a3760, a3755, trivial⟩

theorem a3762 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3763 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3763 ⟨trivial, a3762, trivial⟩

theorem a3764 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3764 ⟨trivial, trivial, trivial, trivial⟩

theorem a3765 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0094.g3765 ⟨trivial, trivial, trivial, trivial, trivial, a3764, trivial⟩

theorem a3766 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0094.g3766 ⟨a3765, trivial, trivial, a3763, trivial⟩

theorem a3767 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0094.g3767 ⟨a3766, a3761, trivial⟩

theorem a3768 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3768 ⟨trivial, trivial, trivial, trivial⟩

theorem a3769 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3769 ⟨trivial, a3768, trivial⟩

theorem a3770 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0094.g3770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3771 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0094.g3771 ⟨a3770, a3769, trivial, trivial, trivial⟩

theorem a3772 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0094.g3772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3773 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0094.g3773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3774 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3774 ⟨trivial, a3773, trivial⟩

theorem a3775 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0094.g3775 ⟨trivial, a3774, trivial, trivial, trivial, a3772, trivial⟩

theorem a3776 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0094.g3776 ⟨a3775, a3771, trivial⟩

theorem a3777 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3778 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3778 ⟨trivial, a3777, trivial⟩

theorem a3779 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3779 ⟨trivial, a3778, trivial⟩

theorem a3780 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0094.g3780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3781 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0094.g3781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3782 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3782 ⟨trivial, a3781, trivial⟩

theorem a3783 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0094.g3783 ⟨trivial, a3782, a3780, trivial⟩

theorem a3784 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3784 ⟨trivial, trivial, trivial, trivial⟩

theorem a3785 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3785 ⟨trivial, a3784, trivial⟩

theorem a3786 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0094.g3786 ⟨trivial, a3785, trivial, trivial, trivial, a3783, trivial⟩

theorem a3787 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0094.g3787 ⟨a3786, a3779, a3776, trivial⟩

theorem a3788 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3788 ⟨trivial, trivial, trivial, trivial⟩

theorem a3789 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3790 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3790 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3791 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3791 ⟨trivial, a3790, trivial⟩

theorem a3792 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0094.g3792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3793 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0094.g3793 ⟨a3792, a3791, a3789, trivial⟩

theorem a3794 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3795 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0094.g3795 ⟨trivial, trivial, trivial, trivial, a3794, trivial⟩

theorem a3796 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0094.g3796 ⟨a3795, a3793, trivial⟩

theorem a3797 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3797 ⟨trivial, a3796, trivial⟩

theorem a3798 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0094.g3798 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3799 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0094.g3799 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3800 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3800 ⟨trivial, a3799, trivial⟩

theorem a3801 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0095.g3801 ⟨trivial, a3800, a3798, trivial⟩

theorem a3802 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3802 ⟨trivial, trivial, trivial, trivial⟩

theorem a3803 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3803 ⟨trivial, a3802, trivial⟩

theorem a3804 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0095.g3804 ⟨trivial, a3803, trivial, a3801, trivial⟩

theorem a3805 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0095.g3805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3806 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0095.g3806 ⟨trivial, trivial, trivial⟩

theorem a3807 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0095.g3807 ⟨trivial, a3806, a3805, trivial⟩

theorem a3808 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3808 ⟨trivial, a3807, trivial⟩

theorem a3809 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0095.g3809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3810 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0095.g3810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3809, trivial⟩

theorem a3811 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0095.g3811 ⟨a3810, a3808, trivial, trivial, trivial, trivial, trivial, a3804, trivial⟩

theorem a3812 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0095.g3812 ⟨a3811, a3797, a3788, trivial, trivial, a3787, trivial⟩

theorem a3813 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0095.g3813 ⟨a3812, a3767, trivial⟩

theorem a3814 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0095.g3814 ⟨trivial, trivial, trivial⟩

theorem a3815 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0095.g3815 ⟨trivial, trivial, trivial, trivial, a3814, trivial⟩

theorem a3816 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0095.g3816 ⟨a3815, trivial, trivial, trivial⟩

theorem a3817 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3817 ⟨trivial, trivial, trivial, trivial⟩

theorem a3818 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0095.g3818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3819 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0095.g3819 ⟨a3818, trivial, trivial, trivial, a3817, trivial⟩

theorem a3820 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0095.g3820 ⟨a3819, trivial, trivial, trivial⟩

theorem a3821 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3821 ⟨trivial, a3820, trivial⟩

theorem a3822 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0095.g3822 ⟨trivial, trivial, trivial⟩

theorem a3823 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0095.g3823 ⟨trivial, trivial, trivial⟩

theorem a3824 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0095.g3824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3825 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0095.g3825 ⟨a3824, a3823, trivial, a3822, trivial⟩

theorem a3826 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0095.g3826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3827 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0095.g3827 ⟨a3826, trivial, trivial, trivial, trivial⟩

theorem a3828 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3828 ⟨trivial, a3827, trivial⟩

theorem a3829 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0095.g3829 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3830 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0095.g3830 ⟨trivial, trivial, trivial, trivial, trivial, a3829, trivial⟩

theorem a3831 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0095.g3831 ⟨a3830, a3828, trivial, trivial, trivial, a3825, trivial⟩

theorem a3832 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0095.g3832 ⟨a3831, a3821, a3816, trivial⟩

theorem a3833 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3833 ⟨trivial, trivial, trivial, trivial⟩

theorem a3834 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3834 ⟨trivial, a3833, trivial⟩

theorem a3835 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0095.g3835 ⟨a3834, a3832, trivial⟩

theorem a3836 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3836 ⟨trivial, trivial, trivial, trivial⟩

theorem a3837 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3837 ⟨trivial, trivial, trivial, trivial⟩

theorem a3838 : GoodAt (mkPar 10 4) tab10 [1, 1, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3838 ⟨trivial, a3837, trivial⟩

theorem a3839 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1, 0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0095.g3839 ⟨trivial, a3838, a3836, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
