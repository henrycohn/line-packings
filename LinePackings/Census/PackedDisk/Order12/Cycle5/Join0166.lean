module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0664
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0665
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0666
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0667
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0165

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a26560 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0664.g26560 ⟨trivial, trivial, trivial, trivial⟩

theorem a26561 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0664.g26561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0664.g26562 ⟨a26561, a26560, trivial, trivial, trivial⟩

theorem a26563 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0664.g26563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26564 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26564 ⟨trivial, a26563, trivial⟩

theorem a26565 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0664.g26565 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26566 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0664.g26566 ⟨trivial, trivial, trivial, trivial, trivial, a26565, trivial⟩

theorem a26567 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0664.g26567 ⟨a26566, a26564, trivial, a26562, trivial⟩

theorem a26568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0664.g26568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26569 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0664.g26569 ⟨trivial, trivial, trivial, trivial, a26568, trivial⟩

theorem a26570 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0664.g26570 ⟨a26569, a26567, trivial⟩

theorem a26571 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0664.g26571 ⟨trivial, trivial, trivial, trivial⟩

theorem a26572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26572 ⟨trivial, a26571, trivial⟩

theorem a26573 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26573 ⟨trivial, a26572, trivial⟩

theorem a26574 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0664.g26574 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0664.g26575 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26576 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26576 ⟨trivial, a26575, trivial⟩

theorem a26577 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0664.g26577 ⟨trivial, a26576, a26574, trivial⟩

theorem a26578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0664.g26578 ⟨trivial, trivial, trivial, trivial⟩

theorem a26579 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26579 ⟨trivial, a26578, trivial⟩

theorem a26580 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0664.g26580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26581 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0664.g26581 ⟨a26580, a26579, trivial, trivial, trivial, a26577, trivial⟩

theorem a26582 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0664.g26582 ⟨a26581, a26573, a26570, trivial⟩

theorem a26583 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26583 ⟨trivial, a26582, trivial⟩

theorem a26584 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0664.g26584 ⟨trivial, trivial, trivial, trivial⟩

theorem a26585 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0664.g26585 ⟨trivial, a26584, trivial, trivial, trivial, trivial, trivial⟩

theorem a26586 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0664.g26586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26587 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26587 ⟨trivial, a26586, trivial⟩

theorem a26588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0664.g26588 ⟨trivial, a26587, trivial, trivial, a26585, trivial⟩

theorem a26589 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0664.g26589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26590 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26590 ⟨trivial, a26589, trivial⟩

theorem a26591 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0664.g26591 ⟨trivial, a26590, a26588, trivial⟩

theorem a26592 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0664.g26592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26593 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0664.g26593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26594 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26594 ⟨trivial, a26593, trivial⟩

theorem a26595 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0664.g26595 ⟨trivial, a26594, a26592, trivial⟩

theorem a26596 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0664.g26596 ⟨trivial, a26595, trivial⟩

theorem a26597 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0664.g26597 ⟨trivial, trivial, trivial, trivial⟩

theorem a26598 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0664.g26598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26597, trivial⟩

theorem a26599 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0664.g26599 ⟨a26598, a26596, trivial, a26591, trivial⟩

theorem a26600 : GoodAt (mkPar 12 5) tab12 [4, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26601 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0665.g26601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26602 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0665.g26602 ⟨trivial, trivial, trivial, trivial, a26601, trivial⟩

theorem a26603 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0665.g26603 ⟨trivial, trivial, a26602, trivial⟩

theorem a26604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0665.g26604 ⟨trivial, trivial, trivial, trivial⟩

theorem a26605 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0665.g26605 ⟨trivial, a26604, trivial⟩

theorem a26606 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0665.g26606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26607 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0665.g26607 ⟨a26606, a26605, trivial, a26603, trivial⟩

theorem a26608 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0665.g26608 ⟨trivial, a26607, trivial⟩

theorem a26609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0665.g26609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26610 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0665.g26610 ⟨trivial, trivial, a26609, trivial⟩

theorem a26611 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0665.g26611 ⟨trivial, trivial, trivial, a26610, trivial⟩

theorem a26612 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26612 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26613 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0665.g26613 ⟨a26612, trivial⟩

theorem a26614 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0665.g26614 ⟨a26613, trivial, trivial, trivial, trivial, trivial, trivial, a26611, trivial⟩

theorem a26615 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 110 Block0665.g26615 ⟨a26614, a26608, trivial, trivial, a26600, trivial, trivial, trivial, a26599, trivial⟩

theorem a26616 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0665.g26616 ⟨a26615, a26583, trivial, a26559, a26552, trivial, trivial, a26544, trivial⟩

theorem a26617 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0665.g26617 ⟨a26616, a26499, a26495, trivial, trivial⟩

theorem a26618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26619 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26619 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26620 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0665.g26620 ⟨trivial, a26619, trivial⟩

theorem a26621 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0665.g26621 ⟨trivial, a26620, a26618, trivial⟩

theorem a26622 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0665.g26622 ⟨a26621, trivial, trivial⟩

theorem a26623 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26624 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0665.g26624 ⟨trivial, a26623, trivial⟩

theorem a26625 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0665.g26625 ⟨trivial, a26624, trivial⟩

theorem a26626 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26627 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0665.g26627 ⟨trivial, a26626, trivial⟩

theorem a26628 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0665.g26628 ⟨trivial, a26627, a26625, trivial⟩

theorem a26629 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0665.g26629 ⟨a26628, a26622, trivial⟩

theorem a26630 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0665.g26630 ⟨trivial, trivial, trivial⟩

theorem a26631 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0665.g26631 ⟨trivial, trivial, a26630, trivial⟩

theorem a26632 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0665.g26632 ⟨trivial, trivial, trivial⟩

theorem a26633 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0665.g26634 ⟨a26633, a26632, a26631, trivial⟩

theorem a26635 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0665.g26635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26636 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0665.g26636 ⟨a26635, trivial, trivial, trivial, trivial⟩

theorem a26637 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0665.g26637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0665.g26638 ⟨a26637, trivial, trivial, trivial, trivial, trivial⟩

theorem a26639 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0665.g26639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26640 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0666.g26640 ⟨a26639, trivial, trivial, trivial, a26638, trivial⟩

theorem a26641 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0666.g26641 ⟨a26640, a26636, trivial⟩

theorem a26642 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0666.g26642 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0666.g26643 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26644 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0666.g26644 ⟨trivial, a26643, trivial⟩

theorem a26645 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0666.g26645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26646 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0666.g26646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26645, trivial⟩

theorem a26647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0666.g26647 ⟨a26646, a26644, a26642, trivial⟩

theorem a26648 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0666.g26648 ⟨trivial, trivial, trivial, trivial⟩

theorem a26649 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0666.g26649 ⟨trivial, a26648, trivial⟩

theorem a26650 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0666.g26650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26651 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0666.g26651 ⟨trivial, trivial, trivial, trivial, trivial, a26650, trivial⟩

theorem a26652 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0666.g26652 ⟨a26651, a26649, trivial, trivial, a26647, trivial⟩

theorem a26653 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0666.g26653 ⟨a26652, a26641, trivial⟩

theorem a26654 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0666.g26654 ⟨trivial, trivial, trivial⟩

theorem a26655 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0666.g26655 ⟨trivial, a26654, trivial⟩

theorem a26656 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0666.g26656 ⟨a26655, a26653, trivial⟩

theorem a26657 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0666.g26657 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26658 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0666.g26658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26659 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0666.g26659 ⟨a26658, trivial, trivial, trivial, a26657, trivial⟩

theorem a26660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0666.g26660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26661 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0666.g26661 ⟨trivial, trivial, trivial, trivial, trivial, a26660, trivial⟩

theorem a26662 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0666.g26662 ⟨a26661, a26659, trivial⟩

theorem a26663 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0666.g26663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26664 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0666.g26664 ⟨trivial, trivial, a26663, trivial⟩

theorem a26665 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0666.g26665 ⟨trivial, trivial, trivial, trivial⟩

theorem a26666 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0666.g26666 ⟨trivial, a26665, trivial⟩

theorem a26667 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0666.g26667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26668 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0666.g26668 ⟨a26667, a26666, trivial, trivial, trivial, trivial, a26664, trivial⟩

theorem a26669 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0666.g26669 ⟨a26668, trivial, a26662, trivial⟩

theorem a26670 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0666.g26670 ⟨trivial, trivial, trivial, trivial⟩

theorem a26671 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0666.g26671 ⟨trivial, trivial, a26670, trivial⟩

theorem a26672 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0666.g26672 ⟨trivial, trivial, trivial, trivial⟩

theorem a26673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0666.g26673 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26674 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0666.g26674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26675 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0666.g26675 ⟨a26674, trivial, a26673, trivial⟩

theorem a26676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0666.g26676 ⟨trivial, trivial, trivial, trivial⟩

theorem a26677 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0666.g26677 ⟨trivial, a26676, trivial⟩

theorem a26678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0666.g26678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26679 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0666.g26679 ⟨trivial, trivial, trivial, trivial, trivial, a26678, trivial⟩

theorem a26680 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0667.g26680 ⟨a26679, a26677, a26675, trivial⟩

theorem a26681 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26681 ⟨trivial, a26680, trivial⟩

theorem a26682 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0667.g26682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26683 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0667.g26683 ⟨trivial, trivial, a26682, trivial⟩

theorem a26684 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0667.g26684 ⟨trivial, trivial, trivial, trivial⟩

theorem a26685 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26685 ⟨trivial, a26684, trivial⟩

theorem a26686 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0667.g26686 ⟨trivial, a26685, trivial, a26683, trivial⟩

theorem a26687 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0667.g26687 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26688 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0667.g26688 ⟨trivial, trivial, trivial, a26687, trivial⟩

theorem a26689 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26689 ⟨trivial, a26688, trivial⟩

theorem a26690 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0667.g26690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26691 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0667.g26691 ⟨a26690, a26689, trivial, trivial, trivial, trivial, a26686, trivial⟩

theorem a26692 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0667.g26692 ⟨a26691, a26681, a26672, a26671, trivial, trivial, a26669, trivial⟩

theorem a26693 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0667.g26693 ⟨a26692, a26656, a26634, trivial, trivial⟩

theorem a26694 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0667.g26694 ⟨trivial, trivial, trivial⟩

theorem a26695 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26695 ⟨trivial, a26694, trivial⟩

theorem a26696 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0667.g26696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0667.g26697 ⟨a26696, a26695, trivial, trivial, trivial⟩

theorem a26698 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26698 ⟨trivial, a26697, trivial⟩

theorem a26699 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0667.g26699 ⟨a26698, a26693, trivial⟩

theorem a26700 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0667.g26700 ⟨trivial, trivial, trivial⟩

theorem a26701 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26701 ⟨trivial, a26700, trivial⟩

theorem a26702 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0667.g26702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26703 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0667.g26703 ⟨a26702, a26701, trivial, trivial, trivial⟩

theorem a26704 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0667.g26704 ⟨trivial, trivial, trivial⟩

theorem a26705 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26705 ⟨trivial, a26704, trivial⟩

theorem a26706 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0667.g26706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26707 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0667.g26707 ⟨a26706, a26705, trivial, trivial, trivial⟩

theorem a26708 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26708 ⟨trivial, a26707, trivial⟩

theorem a26709 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0667.g26709 ⟨trivial, trivial, trivial, trivial⟩

theorem a26710 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0667.g26710 ⟨a26709, a26708, a26703, trivial⟩

theorem a26711 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0667.g26711 ⟨a26710, a26699, trivial⟩

theorem a26712 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0667.g26712 ⟨trivial, trivial, trivial⟩

theorem a26713 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0667.g26713 ⟨trivial, trivial, trivial⟩

theorem a26714 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26714 ⟨trivial, a26713, trivial⟩

theorem a26715 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0667.g26715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0667.g26716 ⟨a26715, a26714, trivial, a26712, trivial⟩

theorem a26717 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0667.g26717 ⟨trivial, trivial, trivial⟩

theorem a26718 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0667.g26718 ⟨trivial, a26717, trivial⟩

theorem a26719 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0667.g26719 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
