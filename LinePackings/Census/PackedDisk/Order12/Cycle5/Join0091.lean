module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0364
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0365
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0366
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0367
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0084
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0086
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0088
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0089
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0090

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a14560 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14560 ⟨trivial, a14559, trivial⟩

theorem a14561 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0364.g14561 ⟨trivial, a14560, trivial, trivial, trivial, trivial, trivial, a14558, trivial⟩

theorem a14562 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0364.g14562 ⟨a14561, a14557, a14546, a14544, trivial, trivial⟩

theorem a14563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0364.g14563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14564 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0364.g14564 ⟨trivial, trivial, a14563, trivial⟩

theorem a14565 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0364.g14565 ⟨trivial, trivial, trivial, trivial⟩

theorem a14566 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0364.g14566 ⟨trivial, trivial, trivial⟩

theorem a14567 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0364.g14567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14568 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0364.g14568 ⟨a14567, trivial, a14566, trivial⟩

theorem a14569 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14569 ⟨trivial, a14568, trivial⟩

theorem a14570 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0364.g14570 ⟨trivial, a14569, trivial, trivial⟩

theorem a14571 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0364.g14571 ⟨trivial, trivial, trivial⟩

theorem a14572 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14572 ⟨trivial, a14571, trivial⟩

theorem a14573 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0364.g14573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14574 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0364.g14574 ⟨a14573, trivial, a14572, trivial⟩

theorem a14575 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14575 ⟨trivial, a14574, trivial⟩

theorem a14576 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0364.g14576 ⟨trivial, trivial, trivial, trivial⟩

theorem a14577 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 223 Block0364.g14577 ⟨trivial, trivial, a14576, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14578 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0364.g14578 ⟨a14577, a14575, a14570, a14565, trivial, trivial⟩

theorem a14579 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14579 ⟨trivial, a14578, trivial⟩

theorem a14580 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0364.g14580 ⟨trivial, trivial, trivial, trivial⟩

theorem a14581 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14581 ⟨trivial, a14580, trivial⟩

theorem a14582 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0364.g14582 ⟨trivial, a14581, trivial, trivial, trivial, trivial, trivial⟩

theorem a14583 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0364.g14583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14584 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14584 ⟨trivial, a14583, trivial⟩

theorem a14585 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0364.g14585 ⟨trivial, a14584, trivial, trivial, trivial, trivial, a14582, trivial⟩

theorem a14586 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0364.g14586 ⟨a14585, a14579, a14564, a14562, trivial⟩

theorem a14587 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0364.g14587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14588 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14588 ⟨trivial, a14587, trivial⟩

theorem a14589 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0364.g14589 ⟨a14588, a14586, trivial⟩

theorem a14590 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0364.g14590 ⟨trivial, trivial, trivial, trivial⟩

theorem a14591 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14591 ⟨trivial, a14590, trivial⟩

theorem a14592 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0364.g14592 ⟨trivial, a14591, trivial, trivial, trivial, trivial⟩

theorem a14593 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0364.g14593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14594 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14594 ⟨trivial, a14593, trivial⟩

theorem a14595 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0364.g14595 ⟨trivial, a14594, trivial, trivial, trivial, a14592, trivial⟩

theorem a14596 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0364.g14596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14597 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0364.g14597 ⟨trivial, a14596, trivial⟩

theorem a14598 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0364.g14598 ⟨trivial, a14597, trivial, trivial, trivial, trivial, trivial⟩

theorem a14599 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0364.g14599 ⟨trivial, trivial, trivial, trivial⟩

theorem a14600 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0365.g14600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14601 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14601 ⟨trivial, a14600, trivial⟩

theorem a14602 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 39 Block0365.g14602 ⟨trivial, a14601, a14599, trivial, trivial, trivial, trivial⟩

theorem a14603 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14603 ⟨trivial, a14602, trivial⟩

theorem a14604 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0365.g14604 ⟨trivial, a14603, trivial, trivial, a14598, trivial⟩

theorem a14605 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14605 ⟨trivial, a14604, trivial⟩

theorem a14606 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0365.g14606 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14607 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0365.g14607 ⟨a14606, trivial⟩

theorem a14608 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0365.g14608 ⟨a14607, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14609 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0365.g14609 ⟨a14608, a14605, trivial, trivial, trivial, trivial, trivial, a14595, trivial⟩

theorem a14610 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0365.g14610 ⟨a14609, a14589, a14543, trivial, trivial, trivial, trivial, a14542, trivial⟩

theorem a14611 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0365.g14611 ⟨a14610, a14510, a14356, trivial, trivial, trivial, a14354, trivial⟩

theorem a14612 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0365.g14612 ⟨a14611, a14238, a13845, trivial, a13841, trivial⟩

theorem a14613 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0365.g14613 ⟨a14612, a13550, trivial⟩

theorem a14614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0365.g14614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0365.g14615 ⟨a14614, trivial, trivial⟩

theorem a14616 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14616 ⟨trivial, a14615, trivial⟩

theorem a14617 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0365.g14617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14618 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0365.g14618 ⟨a14617, trivial, trivial, trivial, trivial, trivial⟩

theorem a14619 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0365.g14619 ⟨a14618, a14616, trivial⟩

theorem a14620 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14620 ⟨trivial, a14619, trivial⟩

theorem a14621 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0365.g14621 ⟨trivial, trivial, trivial, trivial⟩

theorem a14622 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14622 ⟨trivial, a14621, trivial⟩

theorem a14623 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0365.g14623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14624 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0365.g14624 ⟨a14623, trivial⟩

theorem a14625 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0365.g14625 ⟨trivial, a14624, trivial, trivial, trivial, trivial⟩

theorem a14626 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0365.g14626 ⟨a14625, a14622, trivial, trivial, trivial, trivial⟩

theorem a14627 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0365.g14627 ⟨a14626, a14620, trivial, trivial⟩

theorem a14628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0365.g14628 ⟨a14627, trivial, trivial⟩

theorem a14629 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0365.g14629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14630 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0365.g14630 ⟨a14629, trivial, trivial⟩

theorem a14631 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0365.g14631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14632 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14632 ⟨trivial, a14631, trivial⟩

theorem a14633 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0365.g14633 ⟨trivial, a14632, trivial, trivial, trivial, trivial⟩

theorem a14634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0365.g14634 ⟨a14633, trivial, trivial, a14630, trivial⟩

theorem a14635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0365.g14635 ⟨a14634, a14628, trivial⟩

theorem a14636 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0365.g14636 ⟨trivial, trivial, trivial⟩

theorem a14637 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14637 ⟨trivial, a14636, trivial⟩

theorem a14638 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14638 ⟨trivial, a14637, trivial⟩

theorem a14639 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0365.g14639 ⟨trivial, a14638, trivial⟩

theorem a14640 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0366.g14640 ⟨trivial, trivial, trivial⟩

theorem a14641 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14641 ⟨trivial, a14640, trivial⟩

theorem a14642 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0366.g14642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0366.g14643 ⟨a14642, a14641, trivial, trivial, trivial, a14639, trivial⟩

theorem a14644 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0366.g14644 ⟨a14643, trivial, trivial⟩

theorem a14645 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0366.g14645 ⟨trivial, trivial, trivial, trivial⟩

theorem a14646 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0366.g14646 ⟨trivial, trivial, trivial, trivial, trivial, a14645, trivial⟩

theorem a14647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0366.g14647 ⟨a14646, trivial, a14644, trivial⟩

theorem a14648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0366.g14648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0366.g14649 ⟨a14648, trivial, trivial⟩

theorem a14650 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0366.g14650 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0366.g14651 ⟨a14650, a14649, trivial⟩

theorem a14652 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14652 ⟨trivial, a14651, trivial⟩

theorem a14653 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0366.g14653 ⟨trivial, trivial, trivial⟩

theorem a14654 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0366.g14654 ⟨trivial, trivial, trivial, trivial⟩

theorem a14655 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14655 ⟨trivial, a14654, trivial⟩

theorem a14656 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0366.g14656 ⟨trivial, a14655, trivial, trivial, trivial, a14653, trivial⟩

theorem a14657 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0366.g14657 ⟨a14656, a14652, trivial, trivial⟩

theorem a14658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0366.g14658 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14659 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0366.g14659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14660 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14660 ⟨trivial, a14659, trivial⟩

theorem a14661 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0366.g14661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14662 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0366.g14662 ⟨a14661, a14660, trivial, trivial, a14658, trivial⟩

theorem a14663 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0366.g14663 ⟨a14662, a14657, trivial⟩

theorem a14664 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14664 ⟨trivial, a14663, trivial⟩

theorem a14665 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0366.g14665 ⟨trivial, trivial, trivial⟩

theorem a14666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14666 ⟨trivial, a14665, trivial⟩

theorem a14667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0366.g14667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14668 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0366.g14668 ⟨a14667, a14666, trivial, trivial⟩

theorem a14669 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0366.g14669 ⟨trivial, trivial, trivial⟩

theorem a14670 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0366.g14670 ⟨trivial, a14669, trivial, a14668, trivial⟩

theorem a14671 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0366.g14671 ⟨trivial, trivial, trivial⟩

theorem a14672 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14672 ⟨trivial, a14671, trivial⟩

theorem a14673 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0366.g14673 ⟨trivial, a14672, trivial, trivial, trivial⟩

theorem a14674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0366.g14674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14675 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14675 ⟨trivial, a14674, trivial⟩

theorem a14676 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0366.g14676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14677 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0366.g14677 ⟨a14676, a14675, a14673, trivial⟩

theorem a14678 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0366.g14678 ⟨trivial, a14677, trivial⟩

theorem a14679 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0366.g14679 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14680 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0367.g14680 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14681 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14681 ⟨trivial, a14680, trivial⟩

theorem a14682 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0367.g14682 ⟨trivial, a14681, trivial, trivial, trivial, trivial, trivial, a14679, trivial⟩

theorem a14683 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0367.g14683 ⟨a14682, a14678, trivial, trivial, trivial, trivial, a14670, trivial⟩

theorem a14684 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0367.g14684 ⟨a14683, a14664, trivial, trivial, a14647, trivial⟩

theorem a14685 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0367.g14685 ⟨a14684, a14635, trivial⟩

theorem a14686 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0367.g14686 ⟨trivial, trivial, trivial⟩

theorem a14687 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14687 ⟨trivial, a14686, trivial⟩

theorem a14688 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0367.g14688 ⟨trivial, a14687, trivial, trivial, trivial, trivial⟩

theorem a14689 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0367.g14689 ⟨a14688, trivial, trivial⟩

theorem a14690 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14690 ⟨trivial, a14689, trivial⟩

theorem a14691 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0367.g14691 ⟨a14690, a14685, trivial⟩

theorem a14692 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0367.g14692 ⟨a14691, a14613, trivial⟩

theorem a14693 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0367.g14693 ⟨trivial, trivial, trivial⟩

theorem a14694 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14694 ⟨trivial, a14693, trivial⟩

theorem a14695 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0367.g14695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14696 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0367.g14696 ⟨a14695, a14694, trivial, trivial, trivial, trivial⟩

theorem a14697 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0367.g14697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14698 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0367.g14698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14697, trivial⟩

theorem a14699 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0367.g14699 ⟨a14698, trivial, a14696, trivial⟩

theorem a14700 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14700 ⟨trivial, a14699, trivial⟩

theorem a14701 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0367.g14701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14702 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0367.g14702 ⟨trivial, trivial, a14701, trivial⟩

theorem a14703 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0367.g14703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14704 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0367.g14704 ⟨trivial, trivial, trivial, a14703, trivial⟩

theorem a14705 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14705 ⟨trivial, a14704, trivial⟩

theorem a14706 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0367.g14706 ⟨trivial, a14705, trivial, trivial, trivial, trivial, a14702, trivial⟩

theorem a14707 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0367.g14707 ⟨a14706, a14700, trivial, trivial, trivial, trivial⟩

theorem a14708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0367.g14708 ⟨a14707, trivial, trivial⟩

theorem a14709 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0367.g14709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0367.g14710 ⟨a14709, trivial, trivial⟩

theorem a14711 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0367.g14711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14712 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0367.g14712 ⟨trivial, a14711, trivial⟩

theorem a14713 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0367.g14713 ⟨trivial, a14712, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0367.g14714 ⟨a14713, trivial, trivial, a14710, trivial⟩

theorem a14715 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0367.g14715 ⟨a14714, a14708, trivial⟩

theorem a14716 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0367.g14716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14717 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0367.g14717 ⟨a14716, trivial, trivial⟩

theorem a14718 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0367.g14718 ⟨trivial, trivial, a14717, trivial⟩

theorem a14719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0367.g14719 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
