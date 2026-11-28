module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0088
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0089
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0090
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0091
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0019
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0020
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0021

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a3520 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0088.g3520 ⟨trivial, trivial, trivial, a3519, trivial⟩

theorem a3521 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0088.g3521 ⟨trivial, trivial, a3520, trivial⟩

theorem a3522 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0088.g3522 ⟨trivial, a3521, trivial⟩

theorem a3523 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0088.g3523 ⟨trivial, a3522, trivial, trivial, a3518, trivial⟩

theorem a3524 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0088.g3524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3525 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0088.g3525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3526 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0088.g3526 ⟨trivial, a3525, trivial⟩

theorem a3527 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0088.g3527 ⟨trivial, a3526, trivial, trivial, a3524, trivial⟩

theorem a3528 : GoodAt (mkPar 11 4) tab11 [3, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0088.g3528 ⟨a3527, trivial⟩

theorem a3529 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0088.g3529 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3530 : GoodAt (mkPar 11 4) tab11 [4, 4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0088.g3530 ⟨a3529, trivial⟩

theorem a3531 : GoodAt (mkPar 11 4) tab11 [4, 4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0088.g3531 ⟨a3530, a3528, trivial, trivial, a3523, trivial⟩

theorem a3532 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0088.g3532 ⟨a3531, a3515, a3495, trivial, a3480, trivial⟩

theorem a3533 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0088.g3533 ⟨a3532, a3457, a3394, trivial, a3350, trivial⟩

theorem a3534 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0088.g3534 ⟨a3533, a3276, a3145, trivial, trivial⟩

theorem a3535 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0088.g3535 ⟨a3534, trivial, trivial⟩

theorem a3536 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0088.g3536 ⟨trivial, trivial, trivial, trivial⟩

theorem a3537 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0088.g3537 ⟨trivial, trivial, trivial, trivial⟩

theorem a3538 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0088.g3538 ⟨trivial, a3537, trivial⟩

theorem a3539 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0088.g3539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3540 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0088.g3540 ⟨a3539, a3538, trivial, trivial, a3536, trivial⟩

theorem a3541 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0088.g3541 ⟨a3540, trivial, trivial⟩

theorem a3542 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0088.g3542 ⟨a3541, trivial⟩

theorem a3543 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0088.g3543 ⟨trivial, a3542, trivial⟩

theorem a3544 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0088.g3544 ⟨trivial, trivial, trivial⟩

theorem a3545 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0088.g3545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3546 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0088.g3546 ⟨a3545, a3544, trivial, trivial⟩

theorem a3547 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0088.g3547 ⟨a3546, trivial⟩

theorem a3548 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0088.g3548 ⟨trivial, a3547, trivial⟩

theorem a3549 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0088.g3549 ⟨trivial, trivial, trivial, trivial⟩

theorem a3550 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0088.g3550 ⟨a3549, trivial⟩

theorem a3551 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0088.g3551 ⟨trivial, trivial, a3550, trivial⟩

theorem a3552 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0088.g3552 ⟨trivial, a3551, trivial⟩

theorem a3553 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0088.g3553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3554 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0088.g3554 ⟨a3553, a3552, trivial, trivial, trivial, a3548, trivial⟩

theorem a3555 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0088.g3555 ⟨a3554, a3543, trivial⟩

theorem a3556 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0088.g3556 ⟨trivial, trivial, trivial⟩

theorem a3557 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0088.g3557 ⟨trivial, trivial, trivial, trivial⟩

theorem a3558 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0088.g3558 ⟨a3557, a3556, trivial⟩

theorem a3559 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0088.g3559 ⟨trivial, trivial, trivial⟩

theorem a3560 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0089.g3560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3561 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0089.g3561 ⟨a3560, trivial, trivial, trivial, trivial⟩

theorem a3562 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0089.g3562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3563 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3563 ⟨trivial, a3562, trivial⟩

theorem a3564 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0089.g3564 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3565 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0089.g3565 ⟨a3564, a3563, trivial, trivial, a3561, trivial⟩

theorem a3566 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0089.g3566 ⟨a3565, trivial, trivial⟩

theorem a3567 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3567 ⟨trivial, a3566, trivial⟩

theorem a3568 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0089.g3568 ⟨trivial, trivial, trivial, trivial⟩

theorem a3569 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0089.g3569 ⟨a3568, a3567, trivial⟩

theorem a3570 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0089.g3570 ⟨trivial, trivial, trivial, trivial⟩

theorem a3571 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3571 ⟨trivial, a3570, trivial⟩

theorem a3572 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0089.g3572 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3573 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0089.g3573 ⟨a3572, a3571, trivial, trivial, trivial, trivial⟩

theorem a3574 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0089.g3574 ⟨a3573, trivial, trivial⟩

theorem a3575 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3575 ⟨trivial, a3574, trivial⟩

theorem a3576 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3576 ⟨trivial, a3575, trivial⟩

theorem a3577 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3577 ⟨trivial, a3576, trivial⟩

theorem a3578 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0089.g3578 ⟨trivial, trivial, trivial, trivial⟩

theorem a3579 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3579 ⟨trivial, a3578, trivial⟩

theorem a3580 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0089.g3580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3581 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0089.g3581 ⟨a3580, a3579, trivial, trivial⟩

theorem a3582 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3582 ⟨trivial, a3581, trivial⟩

theorem a3583 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3583 ⟨trivial, a3582, trivial⟩

theorem a3584 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0089.g3584 ⟨trivial, trivial, trivial, trivial⟩

theorem a3585 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3585 ⟨trivial, a3584, trivial⟩

theorem a3586 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0089.g3586 ⟨trivial, trivial, a3585, trivial⟩

theorem a3587 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3587 ⟨trivial, a3586, trivial⟩

theorem a3588 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0089.g3588 ⟨trivial, trivial, trivial, trivial⟩

theorem a3589 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0089.g3589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a3588, trivial⟩

theorem a3590 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0089.g3590 ⟨a3589, a3587, trivial, trivial, trivial, a3583, trivial⟩

theorem a3591 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0089.g3591 ⟨a3590, a3577, a3569, trivial⟩

theorem a3592 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0089.g3592 ⟨trivial, trivial, trivial, trivial⟩

theorem a3593 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3593 ⟨trivial, a3592, trivial⟩

theorem a3594 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0089.g3594 ⟨a3593, a3591, trivial⟩

theorem a3595 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0089.g3595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3596 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0089.g3596 ⟨a3595, trivial, trivial⟩

theorem a3597 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0089.g3597 ⟨a3596, trivial⟩

theorem a3598 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0089.g3598 ⟨trivial, a3597, trivial⟩

theorem a3599 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0089.g3599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3600 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0090.g3600 ⟨a3599, trivial, trivial⟩

theorem a3601 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0090.g3601 ⟨a3600, trivial⟩

theorem a3602 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3602 ⟨trivial, a3601, trivial⟩

theorem a3603 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3603 ⟨trivial, a3602, trivial⟩

theorem a3604 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0090.g3604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3605 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0090.g3605 ⟨a3604, a3603, a3598, trivial⟩

theorem a3606 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0090.g3606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3607 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3607 ⟨trivial, a3606, trivial⟩

theorem a3608 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0090.g3608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3609 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0090.g3609 ⟨a3608, a3607, trivial, trivial, trivial⟩

theorem a3610 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3610 ⟨trivial, a3609, trivial⟩

theorem a3611 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3611 ⟨trivial, a3610, trivial⟩

theorem a3612 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0090.g3612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3613 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0090.g3613 ⟨a3612, trivial, trivial, trivial, trivial⟩

theorem a3614 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3614 ⟨trivial, a3613, trivial⟩

theorem a3615 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3615 ⟨trivial, a3614, trivial⟩

theorem a3616 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3616 ⟨trivial, a3615, trivial⟩

theorem a3617 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0090.g3617 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3618 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3618 ⟨trivial, a3617, trivial⟩

theorem a3619 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3619 ⟨trivial, a3618, trivial⟩

theorem a3620 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0090.g3620 ⟨trivial, trivial, trivial, trivial⟩

theorem a3621 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3621 ⟨trivial, a3620, trivial⟩

theorem a3622 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0090.g3622 ⟨trivial, a3621, trivial, trivial, trivial, trivial, a3619, trivial⟩

theorem a3623 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0090.g3623 ⟨a3622, a3616, trivial, a3611, trivial⟩

theorem a3624 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3624 ⟨trivial, a3623, trivial⟩

theorem a3625 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0090.g3625 ⟨trivial, trivial, trivial, trivial⟩

theorem a3626 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0090.g3626 ⟨trivial, trivial, trivial, a3625, trivial⟩

theorem a3627 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0090.g3627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3628 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0090.g3628 ⟨trivial, trivial, a3627, trivial⟩

theorem a3629 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0090.g3629 ⟨trivial, trivial, a3628, trivial⟩

theorem a3630 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0090.g3630 ⟨trivial, trivial, trivial, trivial⟩

theorem a3631 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0090.g3631 ⟨trivial, trivial, a3630, trivial⟩

theorem a3632 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3632 ⟨trivial, a3631, trivial⟩

theorem a3633 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0090.g3633 ⟨trivial, a3632, trivial, trivial, a3629, trivial⟩

theorem a3634 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0090.g3634 ⟨trivial, a3633, trivial⟩

theorem a3635 : GoodAt (mkPar 11 4) tab11 [7, 7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0090.g3635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3636 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0090.g3636 ⟨a3635, a3634, trivial, trivial, trivial, trivial, trivial, a3626, trivial⟩

theorem a3637 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0090.g3637 ⟨a3636, a3624, trivial, trivial, trivial, trivial, trivial, a3605, trivial⟩

theorem a3638 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0090.g3638 ⟨a3637, a3594, a3559, a3558, trivial, a3555, trivial⟩

theorem a3639 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0090.g3639 ⟨a3638, trivial, trivial⟩

theorem a3640 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0091.g3640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3641 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0091.g3641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3642 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3642 ⟨trivial, a3641, trivial⟩

theorem a3643 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0091.g3643 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3644 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0091.g3644 ⟨a3643, a3642, trivial, trivial, a3640, trivial⟩

theorem a3645 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0091.g3645 ⟨a3644, trivial, trivial⟩

theorem a3646 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0091.g3646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3647 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0091.g3647 ⟨a3646, trivial, trivial⟩

theorem a3648 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0091.g3648 ⟨a3647, a3645, trivial⟩

theorem a3649 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3649 ⟨trivial, a3648, trivial⟩

theorem a3650 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0091.g3650 ⟨trivial, trivial, trivial, trivial⟩

theorem a3651 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3651 ⟨trivial, a3650, trivial⟩

theorem a3652 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0091.g3652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3653 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0091.g3653 ⟨a3652, a3651, trivial, trivial⟩

theorem a3654 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3654 ⟨trivial, a3653, trivial⟩

theorem a3655 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3655 ⟨trivial, a3654, trivial⟩

theorem a3656 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0091.g3656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3657 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0091.g3657 ⟨a3656, trivial, trivial, trivial⟩

theorem a3658 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3658 ⟨trivial, a3657, trivial⟩

theorem a3659 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3659 ⟨trivial, a3658, trivial⟩

theorem a3660 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3660 ⟨trivial, a3659, trivial⟩

theorem a3661 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0091.g3661 ⟨trivial, trivial, trivial⟩

theorem a3662 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0091.g3662 ⟨trivial, trivial, a3661, trivial⟩

theorem a3663 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0091.g3663 ⟨trivial, trivial, trivial⟩

theorem a3664 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0091.g3664 ⟨trivial, a3663, trivial, trivial, trivial, trivial, trivial, trivial, a3662, trivial⟩

theorem a3665 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0091.g3665 ⟨a3664, a3660, trivial, trivial, trivial, a3655, trivial⟩

theorem a3666 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0091.g3666 ⟨a3665, a3649, trivial⟩

theorem a3667 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3667 ⟨trivial, a3666, trivial⟩

theorem a3668 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0091.g3668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3669 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0091.g3669 ⟨a3668, trivial, trivial⟩

theorem a3670 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0091.g3670 ⟨a3669, trivial⟩

theorem a3671 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3671 ⟨trivial, a3670, trivial⟩

theorem a3672 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0091.g3672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3673 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0091.g3673 ⟨a3672, a3671, trivial⟩

theorem a3674 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0091.g3674 ⟨trivial, trivial, trivial⟩

theorem a3675 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0091.g3675 ⟨trivial, trivial, trivial, trivial⟩

theorem a3676 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0091.g3676 ⟨trivial, trivial, a3675, trivial⟩

theorem a3677 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0091.g3677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3678 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0091.g3678 ⟨a3677, trivial, trivial⟩

theorem a3679 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0091.g3679 ⟨trivial, a3678, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
