module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0664
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0665
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0666
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0667
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0165

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a26560 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0664.g26560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26561 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26561 ⟨trivial, a26560, trivial⟩

theorem a26562 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26562 ⟨trivial, a26561, trivial⟩

theorem a26563 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0664.g26563 ⟨trivial, trivial, trivial, trivial⟩

theorem a26564 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26564 ⟨trivial, a26563, trivial⟩

theorem a26565 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0664.g26565 ⟨trivial, a26564, trivial, trivial, trivial, trivial, a26562, trivial⟩

theorem a26566 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0664.g26566 ⟨a26565, a26559, trivial, a26554, trivial⟩

theorem a26567 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26567 ⟨trivial, a26566, trivial⟩

theorem a26568 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0664.g26568 ⟨trivial, trivial, trivial, trivial⟩

theorem a26569 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0664.g26569 ⟨trivial, trivial, trivial, a26568, trivial⟩

theorem a26570 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0664.g26570 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26571 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0664.g26571 ⟨trivial, trivial, a26570, trivial⟩

theorem a26572 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0664.g26572 ⟨trivial, trivial, a26571, trivial⟩

theorem a26573 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0664.g26573 ⟨trivial, trivial, trivial, trivial⟩

theorem a26574 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0664.g26574 ⟨trivial, trivial, a26573, trivial⟩

theorem a26575 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26575 ⟨trivial, a26574, trivial⟩

theorem a26576 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0664.g26576 ⟨trivial, a26575, trivial, trivial, a26572, trivial⟩

theorem a26577 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26577 ⟨trivial, a26576, trivial⟩

theorem a26578 : GoodAt (mkPar 11 4) tab11 [7, 7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0664.g26578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26579 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0664.g26579 ⟨a26578, a26577, trivial, trivial, trivial, trivial, trivial, a26569, trivial⟩

theorem a26580 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0664.g26580 ⟨a26579, a26567, trivial, trivial, trivial, trivial, trivial, a26548, trivial⟩

theorem a26581 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0664.g26581 ⟨a26580, a26537, a26502, a26501, trivial, a26498, trivial⟩

theorem a26582 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0664.g26582 ⟨a26581, trivial, trivial⟩

theorem a26583 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0664.g26583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26584 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0664.g26584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26585 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26585 ⟨trivial, a26584, trivial⟩

theorem a26586 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0664.g26586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26587 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0664.g26587 ⟨a26586, a26585, trivial, trivial, a26583, trivial⟩

theorem a26588 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0664.g26588 ⟨a26587, trivial, trivial⟩

theorem a26589 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0664.g26589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26590 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0664.g26590 ⟨a26589, trivial, trivial⟩

theorem a26591 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0664.g26591 ⟨a26590, a26588, trivial⟩

theorem a26592 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26592 ⟨trivial, a26591, trivial⟩

theorem a26593 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0664.g26593 ⟨trivial, trivial, trivial, trivial⟩

theorem a26594 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26594 ⟨trivial, a26593, trivial⟩

theorem a26595 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0664.g26595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26596 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0664.g26596 ⟨a26595, a26594, trivial, trivial⟩

theorem a26597 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26597 ⟨trivial, a26596, trivial⟩

theorem a26598 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0664.g26598 ⟨trivial, a26597, trivial⟩

theorem a26599 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0664.g26599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26600 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0665.g26600 ⟨a26599, trivial, trivial, trivial⟩

theorem a26601 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26601 ⟨trivial, a26600, trivial⟩

theorem a26602 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26602 ⟨trivial, a26601, trivial⟩

theorem a26603 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26603 ⟨trivial, a26602, trivial⟩

theorem a26604 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0665.g26604 ⟨trivial, trivial, trivial⟩

theorem a26605 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0665.g26605 ⟨trivial, trivial, a26604, trivial⟩

theorem a26606 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0665.g26606 ⟨trivial, trivial, trivial⟩

theorem a26607 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0665.g26607 ⟨trivial, a26606, trivial, trivial, trivial, trivial, trivial, trivial, a26605, trivial⟩

theorem a26608 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0665.g26608 ⟨a26607, a26603, trivial, trivial, trivial, a26598, trivial⟩

theorem a26609 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0665.g26609 ⟨a26608, a26592, trivial⟩

theorem a26610 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26610 ⟨trivial, a26609, trivial⟩

theorem a26611 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0665.g26611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26612 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0665.g26612 ⟨a26611, trivial, trivial⟩

theorem a26613 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0665.g26613 ⟨a26612, trivial⟩

theorem a26614 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26614 ⟨trivial, a26613, trivial⟩

theorem a26615 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0665.g26615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26616 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0665.g26616 ⟨a26615, a26614, trivial⟩

theorem a26617 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0665.g26617 ⟨trivial, trivial, trivial⟩

theorem a26618 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0665.g26618 ⟨trivial, trivial, trivial, trivial⟩

theorem a26619 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0665.g26619 ⟨trivial, trivial, a26618, trivial⟩

theorem a26620 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0665.g26620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26621 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0665.g26621 ⟨a26620, trivial, trivial⟩

theorem a26622 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26622 ⟨trivial, a26621, trivial⟩

theorem a26623 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26623 ⟨trivial, a26622, trivial⟩

theorem a26624 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0665.g26624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26625 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0665.g26625 ⟨a26624, trivial, trivial⟩

theorem a26626 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26626 ⟨trivial, a26625, trivial⟩

theorem a26627 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26627 ⟨trivial, a26626, trivial⟩

theorem a26628 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26628 ⟨trivial, a26627, trivial⟩

theorem a26629 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0665.g26629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26630 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0665.g26630 ⟨a26629, a26628, a26623, trivial⟩

theorem a26631 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26631 ⟨trivial, a26630, trivial⟩

theorem a26632 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0665.g26632 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26633 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26633 ⟨trivial, a26632, trivial⟩

theorem a26634 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26634 ⟨trivial, a26633, trivial⟩

theorem a26635 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0665.g26635 ⟨trivial, trivial, trivial⟩

theorem a26636 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26636 ⟨trivial, a26635, trivial⟩

theorem a26637 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0665.g26637 ⟨trivial, a26636, trivial, a26634, trivial⟩

theorem a26638 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0665.g26638 ⟨trivial, a26637, trivial⟩

theorem a26639 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 383 Block0665.g26639 ⟨trivial, a26638, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26640 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 10 Block0666.g26640 ⟨a26639, a26631, a26619, trivial, a26617, trivial, a26616, trivial⟩

theorem a26641 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0666.g26641 ⟨a26640, a26610, trivial, trivial⟩

theorem a26642 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0666.g26642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26643 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0666.g26643 ⟨a26642, trivial, trivial⟩

theorem a26644 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0666.g26644 ⟨trivial, trivial, trivial⟩

theorem a26645 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26645 ⟨trivial, a26644, trivial⟩

theorem a26646 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26646 ⟨trivial, trivial, trivial, trivial⟩

theorem a26647 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26647 ⟨trivial, a26646, trivial⟩

theorem a26648 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0666.g26648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26649 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0666.g26649 ⟨a26648, a26647, trivial⟩

theorem a26650 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26650 ⟨trivial, trivial, trivial, trivial⟩

theorem a26651 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26651 ⟨trivial, a26650, trivial⟩

theorem a26652 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26652 ⟨trivial, trivial, trivial, trivial⟩

theorem a26653 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0666.g26653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26652, trivial⟩

theorem a26654 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0666.g26654 ⟨a26653, a26651, trivial, trivial, trivial, a26649, trivial⟩

theorem a26655 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0666.g26655 ⟨a26654, a26645, a26643, trivial⟩

theorem a26656 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26656 ⟨trivial, a26655, trivial⟩

theorem a26657 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0666.g26657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26658 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0666.g26658 ⟨a26657, trivial, trivial, trivial⟩

theorem a26659 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0666.g26659 ⟨trivial, trivial, trivial⟩

theorem a26660 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0666.g26660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26661 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0666.g26661 ⟨a26660, a26659, trivial, trivial, trivial⟩

theorem a26662 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26662 ⟨trivial, a26661, trivial⟩

theorem a26663 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0666.g26663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26664 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26664 ⟨trivial, a26663, trivial⟩

theorem a26665 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0666.g26665 ⟨trivial, a26664, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26666 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0666.g26666 ⟨a26665, a26662, trivial, trivial, trivial, a26658, trivial⟩

theorem a26667 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0666.g26667 ⟨a26666, a26656, trivial, trivial⟩

theorem a26668 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26668 ⟨trivial, trivial, trivial, trivial⟩

theorem a26669 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26669 ⟨trivial, a26668, trivial⟩

theorem a26670 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0666.g26670 ⟨a26669, a26667, trivial⟩

theorem a26671 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26671 ⟨trivial, trivial, trivial, trivial⟩

theorem a26672 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26672 ⟨trivial, a26671, trivial⟩

theorem a26673 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0666.g26673 ⟨trivial, a26672, trivial⟩

theorem a26674 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0666.g26674 ⟨a26673, a26670, trivial⟩

theorem a26675 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26675 ⟨trivial, trivial, trivial, trivial⟩

theorem a26676 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0666.g26676 ⟨trivial, trivial, trivial, trivial, a26675, trivial⟩

theorem a26677 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0666.g26677 ⟨a26676, trivial, trivial, trivial⟩

theorem a26678 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0666.g26678 ⟨trivial, trivial, trivial, trivial⟩

theorem a26679 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0666.g26679 ⟨a26678, a26677, trivial⟩

theorem a26680 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0667.g26680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26681 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0667.g26681 ⟨a26680, trivial, trivial, trivial, trivial⟩

theorem a26682 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0667.g26682 ⟨a26681, a26679, trivial⟩

theorem a26683 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0667.g26683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26684 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0667.g26684 ⟨a26683, trivial, trivial, trivial, trivial⟩

theorem a26685 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26685 ⟨trivial, a26684, trivial⟩

theorem a26686 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0667.g26686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26687 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0667.g26687 ⟨a26686, a26685, trivial⟩

theorem a26688 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0667.g26688 ⟨trivial, trivial, trivial⟩

theorem a26689 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0667.g26689 ⟨trivial, trivial, a26688, trivial⟩

theorem a26690 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26690 ⟨trivial, a26689, trivial⟩

theorem a26691 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0667.g26691 ⟨trivial, trivial, trivial⟩

theorem a26692 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0667.g26692 ⟨trivial, trivial, a26691, trivial⟩

theorem a26693 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 254 Block0667.g26693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a26692, trivial⟩

theorem a26694 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0667.g26694 ⟨a26693, a26690, trivial, trivial, trivial, a26687, trivial⟩

theorem a26695 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0667.g26695 ⟨a26694, a26682, trivial⟩

theorem a26696 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0667.g26696 ⟨trivial, trivial, trivial⟩

theorem a26697 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0667.g26697 ⟨a26696, a26695, trivial⟩

theorem a26698 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0667.g26698 ⟨trivial, trivial, trivial, trivial⟩

theorem a26699 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0667.g26699 ⟨a26698, trivial⟩

theorem a26700 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26700 ⟨trivial, a26699, trivial⟩

theorem a26701 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0667.g26701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26702 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0667.g26702 ⟨a26701, a26700, trivial⟩

theorem a26703 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0667.g26703 ⟨trivial, trivial, trivial, trivial⟩

theorem a26704 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26704 ⟨trivial, a26703, trivial⟩

theorem a26705 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26705 ⟨trivial, a26704, trivial⟩

theorem a26706 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0667.g26706 ⟨trivial, trivial, trivial⟩

theorem a26707 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26707 ⟨trivial, a26706, trivial⟩

theorem a26708 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26708 ⟨trivial, a26707, trivial⟩

theorem a26709 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0667.g26709 ⟨trivial, trivial, trivial⟩

theorem a26710 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0667.g26710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26709, trivial⟩

theorem a26711 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0667.g26711 ⟨a26710, a26708, a26705, trivial⟩

theorem a26712 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26712 ⟨trivial, a26711, trivial⟩

theorem a26713 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0667.g26713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26714 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26714 ⟨trivial, a26713, trivial⟩

theorem a26715 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0667.g26715 ⟨trivial, a26714, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26716 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0667.g26716 ⟨a26715, a26712, trivial, trivial, trivial, trivial, a26702, trivial⟩

theorem a26717 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0667.g26717 ⟨a26716, a26697, trivial, trivial, trivial⟩

theorem a26718 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0667.g26718 ⟨trivial, trivial, trivial⟩

theorem a26719 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0667.g26719 ⟨trivial, a26718, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
