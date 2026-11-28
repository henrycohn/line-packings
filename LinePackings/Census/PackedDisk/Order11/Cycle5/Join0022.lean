module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0088
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0089
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0090
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0091
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0020
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0021

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a3520 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3520 ⟨trivial, a3519, trivial⟩

theorem a3521 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0088.g3521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3522 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0088.g3522 ⟨a3521, a3520, trivial⟩

theorem a3523 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0088.g3523 ⟨trivial, trivial, trivial, trivial⟩

theorem a3524 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0088.g3524 ⟨a3523, trivial, trivial⟩

theorem a3525 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3525 ⟨trivial, a3524, trivial⟩

theorem a3526 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0088.g3526 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3527 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0088.g3527 ⟨a3526, a3525, trivial⟩

theorem a3528 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3528 ⟨trivial, a3527, trivial⟩

theorem a3529 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0088.g3529 ⟨trivial, trivial, trivial, trivial⟩

theorem a3530 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0088.g3530 ⟨trivial, trivial, trivial, trivial⟩

theorem a3531 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3531 ⟨trivial, a3530, trivial⟩

theorem a3532 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0088.g3532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3533 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0088.g3533 ⟨a3532, a3531, trivial, trivial, trivial, a3529, trivial⟩

theorem a3534 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0088.g3534 ⟨a3533, a3528, a3522, trivial⟩

theorem a3535 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3535 ⟨trivial, a3534, trivial⟩

theorem a3536 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0088.g3536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3537 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0088.g3537 ⟨trivial, trivial, trivial⟩

theorem a3538 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3538 ⟨trivial, a3537, trivial⟩

theorem a3539 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0088.g3539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3540 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0088.g3540 ⟨a3539, a3538, a3536, trivial, trivial⟩

theorem a3541 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0088.g3541 ⟨trivial, trivial, trivial⟩

theorem a3542 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3542 ⟨trivial, a3541, trivial⟩

theorem a3543 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0088.g3543 ⟨trivial, a3542, trivial, trivial⟩

theorem a3544 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0088.g3544 ⟨trivial, trivial, trivial⟩

theorem a3545 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0088.g3545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3546 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0088.g3546 ⟨a3545, trivial, a3544, trivial⟩

theorem a3547 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3547 ⟨trivial, a3546, trivial⟩

theorem a3548 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0088.g3548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3549 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3549 ⟨trivial, a3548, trivial⟩

theorem a3550 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block0088.g3550 ⟨trivial, a3549, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3551 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0088.g3551 ⟨a3550, a3547, trivial, a3543, trivial⟩

theorem a3552 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3552 ⟨trivial, a3551, trivial⟩

theorem a3553 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0088.g3553 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3554 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0088.g3554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3555 : GoodAt (mkPar 11 5) tab11 [7, 6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0088.g3555 ⟨trivial, a3554, trivial⟩

theorem a3556 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block0088.g3556 ⟨trivial, a3555, trivial, trivial, trivial, trivial, trivial, trivial, a3553, trivial⟩

theorem a3557 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0088.g3557 ⟨a3556, a3552, trivial, trivial, trivial, trivial, a3540, trivial⟩

theorem a3558 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0088.g3558 ⟨a3557, a3535, a3517, a3515, trivial⟩

theorem a3559 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0088.g3559 ⟨trivial, trivial, trivial, trivial⟩

theorem a3560 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0089.g3560 ⟨trivial, trivial, trivial, a3559, trivial⟩

theorem a3561 : GoodAt (mkPar 11 5) tab11 [1, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3561 ⟨trivial, a3560, trivial⟩

theorem a3562 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0089.g3562 ⟨a3561, a3558, trivial⟩

theorem a3563 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0089.g3563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3564 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0089.g3564 ⟨a3563, trivial, trivial⟩

theorem a3565 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3565 ⟨trivial, a3564, trivial⟩

theorem a3566 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3566 ⟨trivial, a3565, trivial⟩

theorem a3567 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3567 ⟨trivial, a3566, trivial⟩

theorem a3568 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3568 ⟨trivial, a3567, trivial⟩

theorem a3569 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0089.g3569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3570 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0089.g3570 ⟨a3569, a3568, trivial, trivial⟩

theorem a3571 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0089.g3571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3572 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0089.g3572 ⟨a3571, trivial, trivial, trivial⟩

theorem a3573 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3573 ⟨trivial, a3572, trivial⟩

theorem a3574 : GoodAt (mkPar 11 5) tab11 [0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0089.g3574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3575 : GoodAt (mkPar 11 5) tab11 [7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3575 ⟨trivial, a3574, trivial⟩

theorem a3576 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block0089.g3576 ⟨trivial, a3575, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3577 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0089.g3577 ⟨a3576, a3573, trivial, trivial, a3570, trivial⟩

theorem a3578 : GoodAt (mkPar 11 5) tab11 [4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0089.g3578 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3579 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0089.g3579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3580 : GoodAt (mkPar 11 5) tab11 [6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0089.g3580 ⟨trivial, trivial, a3579, trivial⟩

theorem a3581 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0089.g3581 ⟨trivial, trivial, trivial, trivial⟩

theorem a3582 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0089.g3582 ⟨trivial, trivial, trivial⟩

theorem a3583 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3583 ⟨trivial, a3582, trivial⟩

theorem a3584 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3584 ⟨trivial, a3583, trivial⟩

theorem a3585 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0089.g3585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3586 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0089.g3586 ⟨a3585, a3584, trivial⟩

theorem a3587 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3587 ⟨trivial, a3586, trivial⟩

theorem a3588 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0089.g3588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3589 : GoodAt (mkPar 11 5) tab11 [0, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0089.g3589 ⟨a3588, a3587, a3581, trivial, trivial⟩

theorem a3590 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0089.g3590 ⟨trivial, trivial, trivial⟩

theorem a3591 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0089.g3591 ⟨trivial, trivial, trivial⟩

theorem a3592 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0089.g3592 ⟨trivial, a3591, trivial, trivial⟩

theorem a3593 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0089.g3593 ⟨trivial, trivial, trivial⟩

theorem a3594 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3594 ⟨trivial, a3593, trivial⟩

theorem a3595 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3595 ⟨trivial, a3594, trivial⟩

theorem a3596 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0089.g3596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3597 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0089.g3597 ⟨a3596, a3595, a3592, a3590, trivial⟩

theorem a3598 : GoodAt (mkPar 11 5) tab11 [3, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0089.g3598 ⟨trivial, a3597, trivial⟩

theorem a3599 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0089.g3599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3600 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0090.g3600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3601 : GoodAt (mkPar 11 5) tab11 [6, 4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3601 ⟨trivial, a3600, trivial⟩

theorem a3602 : GoodAt (mkPar 11 5) tab11 [4, 0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0090.g3602 ⟨trivial, a3601, trivial, trivial, trivial, trivial, trivial, a3599, trivial⟩

theorem a3603 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0090.g3603 ⟨a3602, a3598, trivial, trivial, a3589, trivial⟩

theorem a3604 : GoodAt (mkPar 11 5) tab11 [7, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3604 ⟨trivial, a3603, trivial⟩

theorem a3605 : GoodAt (mkPar 11 5) tab11 [0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0090.g3605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3606 : GoodAt (mkPar 11 5) tab11 [0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0090.g3606 ⟨trivial, trivial, trivial, trivial, trivial, a3605, trivial⟩

theorem a3607 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0090.g3607 ⟨trivial, trivial, trivial, trivial⟩

theorem a3608 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3608 ⟨trivial, a3607, trivial⟩

theorem a3609 : GoodAt (mkPar 11 5) tab11 [0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0090.g3609 ⟨trivial, a3608, trivial, trivial, trivial, trivial⟩

theorem a3610 : GoodAt (mkPar 11 5) tab11 [0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0090.g3610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3611 : GoodAt (mkPar 11 5) tab11 [4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3611 ⟨trivial, a3610, trivial⟩

theorem a3612 : GoodAt (mkPar 11 5) tab11 [0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0090.g3612 ⟨trivial, a3611, trivial, trivial, trivial, a3609, trivial⟩

theorem a3613 : GoodAt (mkPar 11 5) tab11 [8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3613 ⟨trivial, a3612, trivial⟩

theorem a3614 : GoodAt (mkPar 11 5) tab11 [9, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0090.g3614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3615 : GoodAt (mkPar 11 5) tab11 [8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 254 Block0090.g3615 ⟨a3614, a3613, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a3606, trivial⟩

theorem a3616 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block0090.g3616 ⟨a3615, a3604, a3580, trivial, a3578, trivial, trivial, trivial, a3577, trivial⟩

theorem a3617 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0090.g3617 ⟨a3616, a3562, a3466, a3460, trivial, trivial, a3458, trivial⟩

theorem a3618 : GoodAt (mkPar 11 5) tab11 [0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0090.g3618 ⟨a3617, a3407, a3268, a3250, trivial⟩

theorem a3619 : GoodAt (mkPar 11 5) tab11 [1, 1, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0090.g3619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3620 : GoodAt (mkPar 11 5) tab11 [1, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0090.g3620 ⟨a3619, trivial, trivial⟩

theorem a3621 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0090.g3621 ⟨trivial, trivial, trivial, trivial⟩

theorem a3622 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0090.g3622 ⟨trivial, trivial, trivial, trivial⟩

theorem a3623 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3623 ⟨trivial, a3622, trivial⟩

theorem a3624 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3624 ⟨trivial, a3623, trivial⟩

theorem a3625 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0090.g3625 ⟨trivial, trivial, trivial, trivial⟩

theorem a3626 : GoodAt (mkPar 11 5) tab11 [6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3626 ⟨trivial, a3625, trivial⟩

theorem a3627 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0090.g3627 ⟨trivial, a3626, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3628 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0090.g3628 ⟨a3627, a3624, trivial, trivial, trivial, a3621, trivial⟩

theorem a3629 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0090.g3629 ⟨a3628, trivial, trivial⟩

theorem a3630 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3630 ⟨trivial, a3629, trivial⟩

theorem a3631 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0090.g3631 ⟨trivial, trivial, trivial⟩

theorem a3632 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0090.g3632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3633 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0090.g3633 ⟨a3632, trivial, trivial⟩

theorem a3634 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3634 ⟨trivial, a3633, trivial⟩

theorem a3635 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3635 ⟨trivial, a3634, trivial⟩

theorem a3636 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0090.g3636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3637 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0090.g3637 ⟨a3636, a3635, trivial, trivial⟩

theorem a3638 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0090.g3638 ⟨trivial, a3637, trivial⟩

theorem a3639 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0090.g3639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3640 : GoodAt (mkPar 11 5) tab11 [3, 4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0091.g3640 ⟨a3639, trivial⟩

theorem a3641 : GoodAt (mkPar 11 5) tab11 [4, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0091.g3641 ⟨trivial, a3640, trivial, trivial, trivial, trivial⟩

theorem a3642 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0091.g3642 ⟨a3641, a3638, trivial, trivial, a3631, trivial⟩

theorem a3643 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0091.g3643 ⟨a3642, a3630, trivial, trivial⟩

theorem a3644 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3644 ⟨a3643, trivial, trivial⟩

theorem a3645 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0091.g3645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3646 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3646 ⟨a3645, trivial, trivial⟩

theorem a3647 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0091.g3647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a3648 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0091.g3648 ⟨trivial, a3647, trivial⟩

theorem a3649 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0091.g3649 ⟨trivial, a3648, trivial, trivial, trivial, trivial⟩

theorem a3650 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0091.g3650 ⟨a3649, trivial, trivial, a3646, trivial⟩

theorem a3651 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0091.g3651 ⟨a3650, a3644, trivial⟩

theorem a3652 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0091.g3652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3653 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3653 ⟨a3652, trivial, trivial⟩

theorem a3654 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0091.g3654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3655 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3655 ⟨a3654, trivial, trivial⟩

theorem a3656 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0091.g3656 ⟨trivial, a3655, trivial⟩

theorem a3657 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0091.g3657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3658 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0091.g3658 ⟨a3657, a3656, trivial, trivial, trivial, a3653, trivial⟩

theorem a3659 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3659 ⟨a3658, trivial, trivial⟩

theorem a3660 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0091.g3660 ⟨trivial, trivial, trivial⟩

theorem a3661 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0091.g3661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3662 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0091.g3662 ⟨a3661, a3660, a3659, trivial⟩

theorem a3663 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0091.g3663 ⟨trivial, trivial, trivial⟩

theorem a3664 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0091.g3664 ⟨trivial, trivial, a3663, trivial⟩

theorem a3665 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0091.g3665 ⟨trivial, trivial, trivial⟩

theorem a3666 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0091.g3666 ⟨trivial, a3665, trivial⟩

theorem a3667 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0091.g3667 ⟨trivial, trivial, trivial⟩

theorem a3668 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0091.g3668 ⟨trivial, a3667, trivial⟩

theorem a3669 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0091.g3669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3670 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0091.g3670 ⟨a3669, a3668, a3666, trivial, trivial, a3664, trivial⟩

theorem a3671 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3671 ⟨a3670, trivial, trivial⟩

theorem a3672 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0091.g3672 ⟨trivial, a3671, trivial⟩

theorem a3673 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0091.g3673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3674 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0091.g3674 ⟨a3673, trivial, trivial⟩

theorem a3675 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0091.g3675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3676 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0091.g3676 ⟨a3675, trivial, trivial, trivial⟩

theorem a3677 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0091.g3677 ⟨trivial, a3676, trivial⟩

theorem a3678 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0091.g3678 ⟨trivial, a3677, trivial, trivial, trivial, a3674, trivial⟩

theorem a3679 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0091.g3679 ⟨a3678, a3672, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
