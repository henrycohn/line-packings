module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0092
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0093
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0094
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0095
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0022

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a3680 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0092.g3680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3681 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0092.g3681 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3682 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3682 ⟨trivial, a3681, trivial⟩

theorem a3683 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0092.g3683 ⟨trivial, a3682, trivial, trivial, a3680, trivial⟩

theorem a3684 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0092.g3684 ⟨a3683, a3679, trivial⟩

theorem a3685 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3685 ⟨trivial, a3684, trivial⟩

theorem a3686 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0092.g3686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3687 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0092.g3687 ⟨a3686, trivial, trivial⟩

theorem a3688 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3688 ⟨trivial, a3687, trivial⟩

theorem a3689 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0092.g3689 ⟨trivial, a3688, trivial, trivial⟩

theorem a3690 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0092.g3690 ⟨trivial, trivial, trivial, a3689, trivial⟩

theorem a3691 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0092.g3691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3692 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0092.g3692 ⟨a3691, trivial, trivial⟩

theorem a3693 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3693 ⟨trivial, a3692, trivial⟩

theorem a3694 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0092.g3694 ⟨trivial, a3693, trivial, trivial, trivial⟩

theorem a3695 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0092.g3695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3696 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3696 ⟨trivial, a3695, trivial⟩

theorem a3697 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0092.g3697 ⟨trivial, a3696, a3694, trivial⟩

theorem a3698 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3698 ⟨trivial, a3697, trivial⟩

theorem a3699 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0092.g3699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3700 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3700 ⟨trivial, a3699, trivial⟩

theorem a3701 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0092.g3701 ⟨trivial, a3700, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3702 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0092.g3702 ⟨a3701, a3698, trivial, trivial, trivial, trivial, a3690, trivial⟩

theorem a3703 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0092.g3703 ⟨a3702, a3685, trivial, trivial, a3662, trivial⟩

theorem a3704 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0092.g3704 ⟨a3703, a3651, trivial⟩

theorem a3705 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0092.g3705 ⟨trivial, trivial, trivial⟩

theorem a3706 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3706 ⟨trivial, a3705, trivial⟩

theorem a3707 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0092.g3707 ⟨trivial, trivial, trivial⟩

theorem a3708 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3708 ⟨trivial, a3707, trivial⟩

theorem a3709 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0092.g3709 ⟨trivial, a3708, trivial, trivial, trivial, trivial⟩

theorem a3710 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0092.g3710 ⟨a3709, a3706, trivial⟩

theorem a3711 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3711 ⟨trivial, a3710, trivial⟩

theorem a3712 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0092.g3712 ⟨a3711, a3704, trivial⟩

theorem a3713 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0092.g3713 ⟨trivial, trivial, trivial⟩

theorem a3714 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3714 ⟨trivial, a3713, trivial⟩

theorem a3715 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0092.g3715 ⟨trivial, trivial, trivial⟩

theorem a3716 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0092.g3716 ⟨trivial, a3715, trivial⟩

theorem a3717 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0092.g3717 ⟨trivial, a3716, trivial, trivial, trivial, trivial⟩

theorem a3718 : GoodAt (mkPar 11 5) tab11 [0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0092.g3718 ⟨a3717, a3714, trivial⟩

theorem a3719 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0092.g3719 ⟨trivial, trivial, trivial⟩

theorem a3720 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0093.g3720 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3721 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0093.g3721 ⟨a3720, a3719, trivial⟩

theorem a3722 : GoodAt (mkPar 11 5) tab11 [1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3722 ⟨trivial, a3721, trivial⟩

theorem a3723 : GoodAt (mkPar 11 5) tab11 [1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0093.g3723 ⟨trivial, a3722, a3718, trivial⟩

theorem a3724 : GoodAt (mkPar 11 5) tab11 [4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0093.g3724 ⟨a3723, a3712, trivial⟩

theorem a3725 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0093.g3725 ⟨trivial, trivial, trivial, trivial⟩

theorem a3726 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3726 ⟨trivial, a3725, trivial⟩

theorem a3727 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0093.g3727 ⟨a3726, trivial⟩

theorem a3728 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0093.g3728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3729 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0093.g3729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3728, trivial⟩

theorem a3730 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0093.g3730 ⟨a3729, trivial, trivial, trivial, trivial⟩

theorem a3731 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3731 ⟨trivial, a3730, trivial⟩

theorem a3732 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0093.g3732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3733 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0093.g3733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3734 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3734 ⟨trivial, a3733, trivial⟩

theorem a3735 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0093.g3735 ⟨trivial, a3734, trivial, trivial, trivial, trivial, a3732, trivial⟩

theorem a3736 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0093.g3736 ⟨a3735, a3731, trivial, trivial⟩

theorem a3737 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0093.g3737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3738 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0093.g3738 ⟨trivial, trivial, trivial, trivial, a3737, trivial⟩

theorem a3739 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0093.g3739 ⟨a3738, a3736, trivial⟩

theorem a3740 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0093.g3740 ⟨a3739, trivial⟩

theorem a3741 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0093.g3741 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3742 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3742 ⟨trivial, a3741, trivial⟩

theorem a3743 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0093.g3743 ⟨trivial, a3742, trivial, trivial⟩

theorem a3744 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3744 ⟨trivial, a3743, trivial⟩

theorem a3745 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0093.g3745 ⟨a3744, trivial⟩

theorem a3746 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0093.g3746 ⟨a3745, a3740, a3727, trivial⟩

theorem a3747 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0093.g3747 ⟨a3746, trivial⟩

theorem a3748 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0093.g3748 ⟨a3747, trivial⟩

theorem a3749 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0093.g3749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3750 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0093.g3750 ⟨a3749, trivial, trivial⟩

theorem a3751 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3751 ⟨trivial, a3750, trivial⟩

theorem a3752 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3752 ⟨trivial, a3751, trivial⟩

theorem a3753 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0093.g3753 ⟨trivial, a3752, trivial, trivial⟩

theorem a3754 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3754 ⟨trivial, a3753, trivial⟩

theorem a3755 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0093.g3755 ⟨trivial, trivial, trivial, trivial⟩

theorem a3756 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0093.g3756 ⟨trivial, a3755, trivial⟩

theorem a3757 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0093.g3757 ⟨trivial, a3756, trivial, trivial, trivial⟩

theorem a3758 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0093.g3758 ⟨a3757, trivial⟩

theorem a3759 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0093.g3759 ⟨trivial, a3758, trivial, trivial, trivial, trivial⟩

theorem a3760 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0094.g3760 ⟨a3759, a3754, trivial, trivial, trivial⟩

theorem a3761 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0094.g3761 ⟨a3760, trivial, trivial⟩

theorem a3762 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0094.g3762 ⟨a3761, a3748, trivial⟩

theorem a3763 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0094.g3763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3764 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0094.g3764 ⟨a3763, trivial, trivial, trivial, trivial⟩

theorem a3765 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0094.g3765 ⟨a3764, trivial, trivial⟩

theorem a3766 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0094.g3766 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3767 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0094.g3767 ⟨a3766, a3765, trivial⟩

theorem a3768 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0094.g3768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3769 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0094.g3769 ⟨a3768, trivial, trivial⟩

theorem a3770 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0094.g3770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3771 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0094.g3771 ⟨a3770, a3769, trivial⟩

theorem a3772 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3772 ⟨trivial, a3771, trivial⟩

theorem a3773 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0094.g3773 ⟨trivial, trivial, trivial, trivial⟩

theorem a3774 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0094.g3774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3775 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0094.g3775 ⟨a3774, trivial, trivial⟩

theorem a3776 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3776 ⟨trivial, a3775, trivial⟩

theorem a3777 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3777 ⟨trivial, a3776, trivial⟩

theorem a3778 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0094.g3778 ⟨trivial, a3777, trivial, trivial⟩

theorem a3779 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0094.g3779 ⟨trivial, trivial, trivial, trivial⟩

theorem a3780 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3780 ⟨trivial, a3779, trivial⟩

theorem a3781 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0094.g3781 ⟨trivial, a3780, a3778, trivial⟩

theorem a3782 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3782 ⟨trivial, a3781, trivial⟩

theorem a3783 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0094.g3783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3784 : GoodAt (mkPar 11 5) tab11 [5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3784 ⟨trivial, a3783, trivial⟩

theorem a3785 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0094.g3785 ⟨trivial, a3784, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3786 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0094.g3786 ⟨a3785, a3782, trivial, trivial, trivial, a3773, trivial⟩

theorem a3787 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0094.g3787 ⟨a3786, a3772, trivial, trivial, a3767, trivial⟩

theorem a3788 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0094.g3788 ⟨a3787, a3762, trivial⟩

theorem a3789 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0094.g3789 ⟨trivial, trivial, trivial⟩

theorem a3790 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0094.g3790 ⟨trivial, trivial, trivial, trivial⟩

theorem a3791 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0094.g3791 ⟨trivial, trivial, trivial, trivial⟩

theorem a3792 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3792 ⟨trivial, a3791, trivial⟩

theorem a3793 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0094.g3793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3794 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0094.g3794 ⟨a3793, a3792, a3790, trivial⟩

theorem a3795 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0094.g3795 ⟨a3794, trivial⟩

theorem a3796 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3796 ⟨trivial, a3795, trivial⟩

theorem a3797 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0094.g3797 ⟨trivial, trivial, trivial⟩

theorem a3798 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0094.g3798 ⟨trivial, a3797, trivial⟩

theorem a3799 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0094.g3799 ⟨trivial, trivial, trivial, trivial⟩

theorem a3800 : GoodAt (mkPar 11 5) tab11 [3, 4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0095.g3800 ⟨a3799, trivial⟩

theorem a3801 : GoodAt (mkPar 11 5) tab11 [4, 1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0095.g3801 ⟨trivial, a3800, trivial, trivial, trivial, trivial⟩

theorem a3802 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0095.g3802 ⟨a3801, a3798, a3796, trivial, a3789, trivial⟩

theorem a3803 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0095.g3803 ⟨a3802, trivial, trivial⟩

theorem a3804 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0095.g3804 ⟨a3803, trivial, trivial⟩

theorem a3805 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0095.g3805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3806 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0095.g3806 ⟨a3805, trivial, trivial, trivial, trivial, trivial⟩

theorem a3807 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0095.g3807 ⟨a3806, trivial, trivial, trivial, trivial⟩

theorem a3808 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0095.g3808 ⟨a3807, a3804, trivial⟩

theorem a3809 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0095.g3809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3810 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0095.g3810 ⟨a3809, trivial, trivial, trivial, trivial, trivial⟩

theorem a3811 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0095.g3811 ⟨a3810, trivial, trivial⟩

theorem a3812 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0095.g3812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3813 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0095.g3813 ⟨a3812, trivial, a3811, trivial⟩

theorem a3814 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0095.g3814 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3815 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0095.g3815 ⟨a3814, trivial, trivial⟩

theorem a3816 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0095.g3816 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3817 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0095.g3817 ⟨a3816, a3815, trivial⟩

theorem a3818 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3818 ⟨trivial, a3817, trivial⟩

theorem a3819 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0095.g3819 ⟨trivial, trivial, trivial⟩

theorem a3820 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3820 ⟨trivial, a3819, trivial⟩

theorem a3821 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0095.g3821 ⟨trivial, a3820, trivial, trivial⟩

theorem a3822 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0095.g3822 ⟨trivial, trivial, trivial, a3821, trivial⟩

theorem a3823 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0095.g3823 ⟨trivial, trivial, trivial, trivial⟩

theorem a3824 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3824 ⟨trivial, a3823, trivial⟩

theorem a3825 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3825 ⟨trivial, a3824, trivial⟩

theorem a3826 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3826 ⟨trivial, a3825, trivial⟩

theorem a3827 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0095.g3827 ⟨trivial, trivial, trivial, trivial⟩

theorem a3828 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0095.g3828 ⟨trivial, trivial, a3827, trivial⟩

theorem a3829 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3829 ⟨trivial, a3828, trivial⟩

theorem a3830 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0095.g3830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3831 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0095.g3831 ⟨trivial, trivial, trivial, trivial⟩

theorem a3832 : GoodAt (mkPar 11 5) tab11 [0, 5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3832 ⟨trivial, a3831, trivial⟩

theorem a3833 : GoodAt (mkPar 11 5) tab11 [5, 6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3833 ⟨trivial, a3832, trivial⟩

theorem a3834 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block0095.g3834 ⟨trivial, trivial, a3833, trivial, trivial, trivial, trivial, a3830, trivial⟩

theorem a3835 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0095.g3835 ⟨a3834, a3829, a3826, trivial, trivial, trivial, a3822, trivial⟩

theorem a3836 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0095.g3836 ⟨a3835, a3818, trivial, trivial, a3813, trivial⟩

theorem a3837 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0095.g3837 ⟨a3836, a3808, trivial⟩

theorem a3838 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0095.g3838 ⟨trivial, trivial, trivial⟩

theorem a3839 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0095.g3839 ⟨trivial, a3838, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
