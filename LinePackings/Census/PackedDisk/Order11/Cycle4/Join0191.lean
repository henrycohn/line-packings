module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0764
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0765
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0766
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0767
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0190

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a30560 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0764.g30560 ⟨a30559, a30558, a30556, trivial, trivial, trivial, trivial⟩

theorem a30561 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0764.g30561 ⟨a30560, a30553, a30547, trivial⟩

theorem a30562 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0764.g30562 ⟨a30561, trivial⟩

theorem a30563 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30564 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0764.g30564 ⟨trivial, trivial, a30563, trivial⟩

theorem a30565 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0764.g30565 ⟨trivial, trivial, trivial, trivial⟩

theorem a30566 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30567 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30567 ⟨trivial, a30566, trivial⟩

theorem a30568 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0764.g30568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30569 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0764.g30569 ⟨a30568, a30567, trivial, trivial⟩

theorem a30570 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30570 ⟨trivial, a30569, trivial⟩

theorem a30571 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30571 ⟨trivial, a30570, trivial⟩

theorem a30572 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0764.g30572 ⟨trivial, trivial, trivial, trivial⟩

theorem a30573 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30573 ⟨trivial, a30572, trivial⟩

theorem a30574 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0764.g30574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30575 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0764.g30575 ⟨a30574, a30573, trivial, trivial⟩

theorem a30576 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30576 ⟨trivial, a30575, trivial⟩

theorem a30577 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30578 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0764.g30578 ⟨a30577, a30576, a30571, a30565, trivial⟩

theorem a30579 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30580 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0764.g30580 ⟨trivial, trivial, trivial, a30579, trivial⟩

theorem a30581 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30582 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30582 ⟨trivial, a30581, trivial⟩

theorem a30583 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0764.g30583 ⟨trivial, a30582, a30580, trivial⟩

theorem a30584 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30585 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30586 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0764.g30586 ⟨a30585, trivial⟩

theorem a30587 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30587 ⟨trivial, a30586, trivial⟩

theorem a30588 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30589 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30589 ⟨trivial, a30588, trivial⟩

theorem a30590 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0764.g30590 ⟨trivial, a30589, a30587, trivial, trivial⟩

theorem a30591 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0764.g30591 ⟨trivial, trivial, trivial, trivial⟩

theorem a30592 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30592 ⟨trivial, a30591, trivial⟩

theorem a30593 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30593 ⟨trivial, a30592, trivial⟩

theorem a30594 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30595 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0764.g30595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30596 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30596 ⟨trivial, a30595, trivial⟩

theorem a30597 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0764.g30597 ⟨trivial, a30596, a30594, trivial⟩

theorem a30598 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0764.g30598 ⟨trivial, a30597, trivial⟩

theorem a30599 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0764.g30599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30600 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0765.g30600 ⟨a30599, a30598, a30593, a30590, a30584, trivial, a30583, trivial⟩

theorem a30601 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0765.g30601 ⟨a30600, a30578, a30564, trivial, trivial⟩

theorem a30602 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0765.g30602 ⟨a30601, a30562, trivial⟩

theorem a30603 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0765.g30603 ⟨trivial, trivial, trivial, trivial⟩

theorem a30604 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0765.g30604 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30605 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0765.g30605 ⟨a30604, a30603, trivial⟩

theorem a30606 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0765.g30606 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30607 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0765.g30607 ⟨trivial, trivial, trivial, trivial⟩

theorem a30608 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30608 ⟨trivial, a30607, trivial⟩

theorem a30609 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0765.g30609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30610 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0765.g30610 ⟨a30609, a30608, a30606, trivial, trivial, trivial, trivial⟩

theorem a30611 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0765.g30611 ⟨a30610, a30605, trivial⟩

theorem a30612 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0765.g30612 ⟨trivial, trivial, trivial⟩

theorem a30613 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30613 ⟨trivial, a30612, trivial⟩

theorem a30614 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0765.g30614 ⟨trivial, a30613, trivial, trivial⟩

theorem a30615 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30615 ⟨trivial, a30614, trivial⟩

theorem a30616 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30616 ⟨trivial, a30615, trivial⟩

theorem a30617 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0765.g30617 ⟨trivial, trivial, trivial, trivial⟩

theorem a30618 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30618 ⟨trivial, a30617, trivial⟩

theorem a30619 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0765.g30619 ⟨trivial, a30618, a30616, trivial⟩

theorem a30620 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0765.g30620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30621 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0765.g30621 ⟨a30620, trivial, trivial⟩

theorem a30622 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0765.g30622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30623 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0765.g30623 ⟨a30622, a30621, trivial⟩

theorem a30624 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30624 ⟨trivial, a30623, trivial⟩

theorem a30625 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30625 ⟨trivial, a30624, trivial⟩

theorem a30626 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0765.g30626 ⟨trivial, trivial, trivial, trivial⟩

theorem a30627 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0765.g30627 ⟨trivial, trivial, trivial⟩

theorem a30628 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0765.g30628 ⟨trivial, a30627, trivial, trivial, trivial, trivial⟩

theorem a30629 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0765.g30629 ⟨a30628, a30626, trivial⟩

theorem a30630 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0765.g30630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30631 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0765.g30631 ⟨trivial, trivial, trivial, trivial⟩

theorem a30632 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30632 ⟨trivial, a30631, trivial⟩

theorem a30633 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 39 Block0765.g30633 ⟨trivial, a30632, a30630, trivial, trivial, trivial, trivial⟩

theorem a30634 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0765.g30634 ⟨a30633, a30629, trivial⟩

theorem a30635 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30635 ⟨trivial, a30634, trivial⟩

theorem a30636 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0765.g30636 ⟨trivial, trivial, trivial⟩

theorem a30637 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0765.g30637 ⟨trivial, a30636, trivial⟩

theorem a30638 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0765.g30638 ⟨trivial, a30637, trivial, trivial⟩

theorem a30639 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0765.g30639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30640 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30640 ⟨trivial, a30639, trivial⟩

theorem a30641 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30641 ⟨trivial, a30640, trivial⟩

theorem a30642 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0766.g30642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30643 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30643 ⟨trivial, a30642, trivial⟩

theorem a30644 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0766.g30644 ⟨trivial, a30643, a30641, trivial, trivial⟩

theorem a30645 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0766.g30645 ⟨trivial, trivial, trivial, trivial⟩

theorem a30646 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30646 ⟨trivial, a30645, trivial⟩

theorem a30647 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30647 ⟨trivial, a30646, trivial⟩

theorem a30648 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0766.g30648 ⟨trivial, trivial, trivial⟩

theorem a30649 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30649 ⟨trivial, a30648, trivial⟩

theorem a30650 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0766.g30650 ⟨trivial, a30649, trivial, trivial⟩

theorem a30651 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30651 ⟨trivial, a30650, trivial⟩

theorem a30652 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0766.g30652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30653 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0766.g30653 ⟨a30652, a30651, a30647, a30644, trivial, trivial, trivial, a30638, trivial⟩

theorem a30654 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0766.g30654 ⟨a30653, a30635, a30625, a30619, trivial, a30611, trivial⟩

theorem a30655 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0766.g30655 ⟨a30654, a30602, trivial⟩

theorem a30656 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0766.g30656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30657 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0766.g30657 ⟨a30656, trivial, trivial⟩

theorem a30658 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0766.g30658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30659 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0766.g30659 ⟨a30658, a30657, trivial⟩

theorem a30660 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30660 ⟨trivial, a30659, trivial⟩

theorem a30661 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0766.g30661 ⟨a30660, a30655, trivial⟩

theorem a30662 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0766.g30662 ⟨trivial, trivial, trivial, trivial⟩

theorem a30663 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0766.g30663 ⟨a30662, trivial⟩

theorem a30664 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0766.g30664 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30665 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0766.g30665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30666 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30666 ⟨trivial, a30665, trivial⟩

theorem a30667 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30667 ⟨trivial, a30666, trivial⟩

theorem a30668 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0766.g30668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30669 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0766.g30669 ⟨a30668, a30667, a30664, trivial, trivial, trivial⟩

theorem a30670 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0766.g30670 ⟨a30669, a30663, trivial⟩

theorem a30671 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0766.g30671 ⟨trivial, trivial, trivial⟩

theorem a30672 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0766.g30672 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30673 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0766.g30673 ⟨trivial, trivial, trivial, trivial⟩

theorem a30674 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0766.g30674 ⟨trivial, a30673, trivial⟩

theorem a30675 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0766.g30675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30676 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 26 Block0766.g30676 ⟨a30675, a30674, trivial, trivial, a30672, trivial, a30671, trivial⟩

theorem a30677 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0766.g30677 ⟨a30676, a30670, trivial⟩

theorem a30678 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0766.g30678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30679 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0766.g30679 ⟨trivial, trivial, trivial, trivial⟩

theorem a30680 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0767.g30680 ⟨trivial, trivial, a30679, trivial⟩

theorem a30681 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0767.g30681 ⟨trivial, trivial, trivial⟩

theorem a30682 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0767.g30682 ⟨trivial, trivial, a30681, trivial⟩

theorem a30683 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30683 ⟨trivial, a30682, trivial⟩

theorem a30684 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0767.g30684 ⟨trivial, a30683, a30680, trivial, trivial⟩

theorem a30685 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0767.g30685 ⟨trivial, trivial, trivial⟩

theorem a30686 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0767.g30686 ⟨trivial, trivial, trivial⟩

theorem a30687 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30687 ⟨trivial, a30686, trivial⟩

theorem a30688 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0767.g30688 ⟨trivial, a30687, a30685, trivial⟩

theorem a30689 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0767.g30689 ⟨trivial, trivial, a30688, trivial⟩

theorem a30690 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0767.g30690 ⟨trivial, trivial, trivial, trivial⟩

theorem a30691 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0767.g30691 ⟨a30690, trivial⟩

theorem a30692 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0767.g30692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30693 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0767.g30693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30694 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30694 ⟨trivial, a30693, trivial⟩

theorem a30695 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30695 ⟨trivial, a30694, trivial⟩

theorem a30696 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0767.g30696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30697 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0767.g30697 ⟨a30696, a30695, a30692, trivial, trivial, trivial⟩

theorem a30698 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0767.g30698 ⟨a30697, a30691, trivial⟩

theorem a30699 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0767.g30699 ⟨trivial, trivial, trivial, trivial⟩

theorem a30700 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0767.g30700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30701 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0767.g30701 ⟨a30700, a30699, trivial⟩

theorem a30702 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0767.g30702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30703 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0767.g30703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30704 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 23 Block0767.g30704 ⟨a30703, trivial, a30702, trivial, trivial, trivial, trivial⟩

theorem a30705 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0767.g30705 ⟨a30704, a30701, trivial⟩

theorem a30706 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30706 ⟨trivial, a30705, trivial⟩

theorem a30707 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0767.g30707 ⟨trivial, trivial, trivial⟩

theorem a30708 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0767.g30708 ⟨trivial, trivial, trivial, trivial⟩

theorem a30709 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30709 ⟨trivial, a30708, trivial⟩

theorem a30710 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0767.g30710 ⟨trivial, a30709, trivial, trivial, trivial, trivial, a30707, trivial⟩

theorem a30711 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0767.g30711 ⟨a30710, a30706, a30698, trivial⟩

theorem a30712 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30712 ⟨trivial, a30711, trivial⟩

theorem a30713 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0767.g30713 ⟨trivial, trivial, trivial⟩

theorem a30714 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0767.g30714 ⟨trivial, trivial, trivial⟩

theorem a30715 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30715 ⟨trivial, a30714, trivial⟩

theorem a30716 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0767.g30716 ⟨trivial, a30715, a30713, trivial⟩

theorem a30717 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0767.g30717 ⟨trivial, trivial, trivial, trivial⟩

theorem a30718 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0767.g30718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30719 : GoodAt (mkPar 11 4) tab11 [2, 5, 6, 3, 0, 4, 3, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0767.g30719 ⟨trivial, a30718, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
