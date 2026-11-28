module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0092
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0093
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0094
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0095
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0022

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a3680 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3680 ⟨trivial, a3679, trivial⟩

theorem a3681 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0092.g3681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3682 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0092.g3682 ⟨a3681, trivial, trivial⟩

theorem a3683 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3683 ⟨trivial, a3682, trivial⟩

theorem a3684 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3684 ⟨trivial, a3683, trivial⟩

theorem a3685 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3685 ⟨trivial, a3684, trivial⟩

theorem a3686 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0092.g3686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3687 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0092.g3687 ⟨a3686, a3685, a3680, trivial⟩

theorem a3688 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3688 ⟨trivial, a3687, trivial⟩

theorem a3689 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0092.g3689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3690 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3690 ⟨trivial, a3689, trivial⟩

theorem a3691 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3691 ⟨trivial, a3690, trivial⟩

theorem a3692 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0092.g3692 ⟨trivial, trivial, trivial⟩

theorem a3693 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3693 ⟨trivial, a3692, trivial⟩

theorem a3694 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0092.g3694 ⟨trivial, a3693, trivial, a3691, trivial⟩

theorem a3695 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3695 ⟨trivial, a3694, trivial⟩

theorem a3696 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0092.g3696 ⟨trivial, a3695, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3697 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 10 Block0092.g3697 ⟨a3696, a3688, a3676, trivial, a3674, trivial, a3673, trivial⟩

theorem a3698 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0092.g3698 ⟨a3697, a3667, trivial, trivial⟩

theorem a3699 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0092.g3699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3700 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0092.g3700 ⟨a3699, trivial, trivial⟩

theorem a3701 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0092.g3701 ⟨trivial, trivial, trivial⟩

theorem a3702 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3702 ⟨trivial, a3701, trivial⟩

theorem a3703 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3703 ⟨trivial, trivial, trivial, trivial⟩

theorem a3704 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3704 ⟨trivial, a3703, trivial⟩

theorem a3705 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0092.g3705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3706 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0092.g3706 ⟨a3705, a3704, trivial⟩

theorem a3707 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3707 ⟨trivial, trivial, trivial, trivial⟩

theorem a3708 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3708 ⟨trivial, a3707, trivial⟩

theorem a3709 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0092.g3709 ⟨trivial, trivial, trivial, trivial⟩

theorem a3710 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0092.g3710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3709, trivial⟩

theorem a3711 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0092.g3711 ⟨a3710, a3708, trivial, trivial, trivial, a3706, trivial⟩

theorem a3712 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0092.g3712 ⟨a3711, a3702, a3700, trivial⟩

theorem a3713 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3713 ⟨trivial, a3712, trivial⟩

theorem a3714 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0092.g3714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3715 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0092.g3715 ⟨a3714, trivial, trivial, trivial⟩

theorem a3716 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0092.g3716 ⟨trivial, trivial, trivial⟩

theorem a3717 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0092.g3717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3718 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0092.g3718 ⟨a3717, a3716, trivial, trivial, trivial⟩

theorem a3719 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0092.g3719 ⟨trivial, a3718, trivial⟩

theorem a3720 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0093.g3720 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3721 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3721 ⟨trivial, a3720, trivial⟩

theorem a3722 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0093.g3722 ⟨trivial, a3721, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3723 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0093.g3723 ⟨a3722, a3719, trivial, trivial, trivial, a3715, trivial⟩

theorem a3724 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0093.g3724 ⟨a3723, a3713, trivial, trivial⟩

theorem a3725 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0093.g3725 ⟨trivial, trivial, trivial, trivial⟩

theorem a3726 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3726 ⟨trivial, a3725, trivial⟩

theorem a3727 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3727 ⟨a3726, a3724, trivial⟩

theorem a3728 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0093.g3728 ⟨trivial, trivial, trivial, trivial⟩

theorem a3729 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3729 ⟨trivial, a3728, trivial⟩

theorem a3730 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3730 ⟨trivial, a3729, trivial⟩

theorem a3731 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3731 ⟨a3730, a3727, trivial⟩

theorem a3732 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0093.g3732 ⟨trivial, trivial, trivial, trivial⟩

theorem a3733 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0093.g3733 ⟨trivial, trivial, trivial, trivial, a3732, trivial⟩

theorem a3734 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0093.g3734 ⟨a3733, trivial, trivial, trivial⟩

theorem a3735 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0093.g3735 ⟨trivial, trivial, trivial, trivial⟩

theorem a3736 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3736 ⟨a3735, a3734, trivial⟩

theorem a3737 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0093.g3737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3738 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0093.g3738 ⟨a3737, trivial, trivial, trivial, trivial⟩

theorem a3739 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3739 ⟨a3738, a3736, trivial⟩

theorem a3740 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0093.g3740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3741 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0093.g3741 ⟨a3740, trivial, trivial, trivial, trivial⟩

theorem a3742 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3742 ⟨trivial, a3741, trivial⟩

theorem a3743 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0093.g3743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3744 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3744 ⟨a3743, a3742, trivial⟩

theorem a3745 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0093.g3745 ⟨trivial, trivial, trivial⟩

theorem a3746 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0093.g3746 ⟨trivial, trivial, a3745, trivial⟩

theorem a3747 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3747 ⟨trivial, a3746, trivial⟩

theorem a3748 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0093.g3748 ⟨trivial, trivial, trivial⟩

theorem a3749 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0093.g3749 ⟨trivial, trivial, a3748, trivial⟩

theorem a3750 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0093.g3750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a3749, trivial⟩

theorem a3751 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0093.g3751 ⟨a3750, a3747, trivial, trivial, trivial, a3744, trivial⟩

theorem a3752 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3752 ⟨a3751, a3739, trivial⟩

theorem a3753 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0093.g3753 ⟨trivial, trivial, trivial⟩

theorem a3754 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3754 ⟨a3753, a3752, trivial⟩

theorem a3755 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0093.g3755 ⟨trivial, trivial, trivial, trivial⟩

theorem a3756 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0093.g3756 ⟨a3755, trivial⟩

theorem a3757 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0093.g3757 ⟨trivial, a3756, trivial⟩

theorem a3758 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0093.g3758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3759 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0093.g3759 ⟨a3758, a3757, trivial⟩

theorem a3760 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3760 ⟨trivial, trivial, trivial, trivial⟩

theorem a3761 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3761 ⟨trivial, a3760, trivial⟩

theorem a3762 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3762 ⟨trivial, a3761, trivial⟩

theorem a3763 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0094.g3763 ⟨trivial, trivial, trivial⟩

theorem a3764 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3764 ⟨trivial, a3763, trivial⟩

theorem a3765 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3765 ⟨trivial, a3764, trivial⟩

theorem a3766 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0094.g3766 ⟨trivial, trivial, trivial⟩

theorem a3767 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0094.g3767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3766, trivial⟩

theorem a3768 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0094.g3768 ⟨a3767, a3765, a3762, trivial⟩

theorem a3769 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3769 ⟨trivial, a3768, trivial⟩

theorem a3770 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3771 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3771 ⟨trivial, a3770, trivial⟩

theorem a3772 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0094.g3772 ⟨trivial, a3771, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3773 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0094.g3773 ⟨a3772, a3769, trivial, trivial, trivial, trivial, a3759, trivial⟩

theorem a3774 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0094.g3774 ⟨a3773, a3754, trivial, trivial, trivial⟩

theorem a3775 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0094.g3775 ⟨trivial, trivial, trivial⟩

theorem a3776 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3776 ⟨trivial, a3775, trivial⟩

theorem a3777 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0094.g3777 ⟨trivial, a3776, trivial, trivial, trivial⟩

theorem a3778 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3778 ⟨trivial, a3777, trivial⟩

theorem a3779 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0094.g3779 ⟨a3778, a3774, trivial⟩

theorem a3780 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3780 ⟨trivial, trivial, trivial, trivial⟩

theorem a3781 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0094.g3781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3782 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0094.g3782 ⟨a3781, trivial, trivial, trivial⟩

theorem a3783 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3783 ⟨trivial, a3782, trivial⟩

theorem a3784 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3784 ⟨trivial, a3783, trivial⟩

theorem a3785 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3785 ⟨trivial, trivial, trivial, trivial⟩

theorem a3786 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3786 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3787 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3787 ⟨trivial, a3786, trivial⟩

theorem a3788 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3788 ⟨trivial, a3787, trivial⟩

theorem a3789 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0094.g3789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3788, trivial⟩

theorem a3790 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0094.g3790 ⟨a3789, a3785, a3784, trivial⟩

theorem a3791 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3791 ⟨trivial, a3790, trivial⟩

theorem a3792 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3792 ⟨trivial, trivial, trivial, trivial⟩

theorem a3793 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0094.g3793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3794 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0094.g3794 ⟨trivial, a3793, trivial⟩

theorem a3795 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0094.g3795 ⟨trivial, a3794, trivial, trivial, trivial, trivial, trivial, a3792, trivial⟩

theorem a3796 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0094.g3796 ⟨a3795, a3791, a3780, trivial, trivial⟩

theorem a3797 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3797 ⟨trivial, trivial, trivial, trivial⟩

theorem a3798 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3798 ⟨trivial, trivial, trivial, trivial⟩

theorem a3799 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0094.g3799 ⟨trivial, trivial, trivial, trivial⟩

theorem a3800 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0095.g3800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3801 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0095.g3801 ⟨a3800, a3799, trivial, a3798, trivial⟩

theorem a3802 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3802 ⟨trivial, a3801, trivial⟩

theorem a3803 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0095.g3803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3804 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0095.g3804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3805 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3805 ⟨trivial, a3804, trivial⟩

theorem a3806 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0095.g3806 ⟨trivial, a3805, trivial, trivial, trivial, trivial, a3803, trivial⟩

theorem a3807 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0095.g3807 ⟨a3806, a3802, a3797, trivial, trivial, trivial⟩

theorem a3808 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3808 ⟨trivial, a3807, trivial⟩

theorem a3809 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3809 ⟨trivial, a3808, trivial⟩

theorem a3810 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3810 ⟨trivial, trivial, trivial, trivial⟩

theorem a3811 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0095.g3811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3812 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3812 ⟨trivial, a3811, trivial⟩

theorem a3813 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0095.g3813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3814 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0095.g3814 ⟨a3813, trivial, a3812, trivial⟩

theorem a3815 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3815 ⟨trivial, trivial, trivial, trivial⟩

theorem a3816 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3816 ⟨trivial, trivial, trivial, trivial⟩

theorem a3817 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0095.g3817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a3816, trivial⟩

theorem a3818 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0095.g3818 ⟨a3817, a3815, a3814, trivial⟩

theorem a3819 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3819 ⟨trivial, a3818, trivial⟩

theorem a3820 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3820 ⟨trivial, trivial, trivial, trivial⟩

theorem a3821 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0095.g3821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3822 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3822 ⟨trivial, a3821, trivial⟩

theorem a3823 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0095.g3823 ⟨trivial, a3822, trivial, trivial, trivial, trivial, trivial, a3820, trivial⟩

theorem a3824 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0095.g3824 ⟨a3823, a3819, a3810, trivial, trivial, trivial⟩

theorem a3825 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3825 ⟨trivial, a3824, trivial⟩

theorem a3826 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0095.g3826 ⟨trivial, trivial, trivial, trivial⟩

theorem a3827 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0095.g3827 ⟨trivial, trivial, trivial, a3826, trivial⟩

theorem a3828 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3828 ⟨trivial, a3827, trivial⟩

theorem a3829 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0095.g3829 ⟨trivial, a3828, trivial, trivial, trivial, trivial⟩

theorem a3830 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0095.g3830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3831 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3831 ⟨trivial, a3830, trivial⟩

theorem a3832 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0095.g3832 ⟨trivial, a3831, trivial, trivial, trivial, trivial, trivial⟩

theorem a3833 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0095.g3833 ⟨a3832, trivial⟩

theorem a3834 : GoodAt (mkPar 11 4) tab11 [3, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3834 ⟨trivial, a3833, trivial⟩

theorem a3835 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0095.g3835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3836 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3836 ⟨trivial, a3835, trivial⟩

theorem a3837 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0095.g3837 ⟨trivial, a3836, trivial, trivial, trivial, trivial, trivial⟩

theorem a3838 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0095.g3838 ⟨trivial, a3837, trivial⟩

theorem a3839 : GoodAt (mkPar 11 4) tab11 [5, 5, 5, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0095.g3839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
