module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0764
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0765
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0766
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0767
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0190

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a30560 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0764.g30560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30561 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0764.g30561 ⟨a30560, a30559, a30557, a30550, a30547, trivial, trivial, a30546, trivial⟩

theorem a30562 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0764.g30562 ⟨a30561, a30541, a30525, trivial, trivial, a30515, trivial⟩

theorem a30563 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0764.g30563 ⟨a30562, trivial, trivial⟩

theorem a30564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0764.g30564 ⟨trivial, trivial, trivial⟩

theorem a30565 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0764.g30565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30566 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0764.g30566 ⟨a30565, a30564, trivial, trivial⟩

theorem a30567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0764.g30567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30568 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0764.g30568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0764.g30569 ⟨a30568, trivial, trivial, trivial, trivial, trivial, a30567, trivial⟩

theorem a30570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0764.g30570 ⟨a30569, a30566, trivial⟩

theorem a30571 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0764.g30571 ⟨trivial, a30570, trivial⟩

theorem a30572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0764.g30572 ⟨trivial, trivial, trivial, trivial⟩

theorem a30573 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0764.g30573 ⟨trivial, trivial, trivial, trivial⟩

theorem a30574 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0764.g30574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30575 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0764.g30575 ⟨trivial, trivial, trivial, trivial⟩

theorem a30576 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0764.g30576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30577 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0764.g30577 ⟨a30576, trivial, a30575, trivial⟩

theorem a30578 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0764.g30578 ⟨trivial, a30577, trivial⟩

theorem a30579 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0764.g30579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30580 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0764.g30580 ⟨a30579, a30578, trivial, a30574, a30573, trivial, trivial, a30572, trivial⟩

theorem a30581 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0764.g30581 ⟨a30580, a30571, trivial, trivial⟩

theorem a30582 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0764.g30582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0764.g30583 ⟨a30582, trivial, trivial⟩

theorem a30584 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0764.g30584 ⟨trivial, a30583, trivial⟩

theorem a30585 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0764.g30585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30586 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0764.g30586 ⟨a30585, a30584, trivial, trivial⟩

theorem a30587 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0764.g30587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30588 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0764.g30588 ⟨a30587, trivial, trivial, trivial⟩

theorem a30589 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0764.g30589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30590 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0764.g30590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a30589, trivial⟩

theorem a30591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0764.g30591 ⟨a30590, a30588, trivial⟩

theorem a30592 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0764.g30592 ⟨trivial, a30591, trivial⟩

theorem a30593 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0764.g30593 ⟨trivial, trivial, trivial, trivial⟩

theorem a30594 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0764.g30594 ⟨trivial, a30593, trivial⟩

theorem a30595 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0764.g30595 ⟨trivial, a30594, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30596 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0764.g30596 ⟨a30595, a30592, trivial, trivial⟩

theorem a30597 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0764.g30597 ⟨trivial, a30596, trivial⟩

theorem a30598 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0764.g30598 ⟨trivial, a30597, a30586, trivial⟩

theorem a30599 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0764.g30599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30600 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0765.g30600 ⟨a30599, trivial, trivial⟩

theorem a30601 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0765.g30601 ⟨a30600, trivial⟩

theorem a30602 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0765.g30602 ⟨trivial, trivial, trivial, trivial⟩

theorem a30603 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30603 ⟨trivial, a30602, trivial⟩

theorem a30604 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0765.g30604 ⟨trivial, a30603, trivial, trivial, trivial⟩

theorem a30605 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0765.g30605 ⟨trivial, trivial, trivial, trivial⟩

theorem a30606 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0765.g30606 ⟨trivial, trivial, a30605, trivial⟩

theorem a30607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0765.g30607 ⟨trivial, trivial, trivial, trivial⟩

theorem a30608 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30608 ⟨trivial, a30607, trivial⟩

theorem a30609 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0765.g30609 ⟨trivial, a30608, trivial, trivial, trivial⟩

theorem a30610 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30610 ⟨trivial, a30609, trivial⟩

theorem a30611 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0765.g30611 ⟨trivial, a30610, trivial, trivial⟩

theorem a30612 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0765.g30612 ⟨trivial, trivial, trivial, trivial⟩

theorem a30613 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0765.g30613 ⟨a30612, trivial⟩

theorem a30614 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 142 Block0765.g30614 ⟨trivial, a30613, a30611, a30606, trivial, trivial, trivial, a30604, trivial⟩

theorem a30615 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0765.g30615 ⟨a30614, a30601, a30598, trivial, trivial, a30581, trivial⟩

theorem a30616 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0765.g30616 ⟨a30615, a30563, trivial⟩

theorem a30617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0765.g30617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0765.g30618 ⟨a30617, trivial, trivial⟩

theorem a30619 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30619 ⟨trivial, a30618, trivial⟩

theorem a30620 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30620 ⟨trivial, a30619, trivial⟩

theorem a30621 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0765.g30621 ⟨a30620, a30616, trivial⟩

theorem a30622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0765.g30622 ⟨trivial, trivial, trivial, trivial⟩

theorem a30623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30623 ⟨trivial, a30622, trivial⟩

theorem a30624 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0765.g30624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30625 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0765.g30625 ⟨trivial, trivial, trivial, trivial, a30624, trivial⟩

theorem a30626 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0765.g30626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30627 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0765.g30627 ⟨trivial, trivial, trivial, a30626, trivial, trivial⟩

theorem a30628 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0765.g30628 ⟨trivial, trivial, trivial, trivial⟩

theorem a30629 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0765.g30629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30630 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0765.g30630 ⟨a30629, a30628, trivial⟩

theorem a30631 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30631 ⟨trivial, a30630, trivial⟩

theorem a30632 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0765.g30632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0765.g30633 ⟨a30632, a30631, a30627, a30625, trivial, trivial, a30623, trivial⟩

theorem a30634 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0765.g30634 ⟨a30633, trivial, trivial⟩

theorem a30635 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0765.g30635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0765.g30636 ⟨a30635, trivial, trivial⟩

theorem a30637 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30637 ⟨trivial, a30636, trivial⟩

theorem a30638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0765.g30638 ⟨trivial, trivial, trivial⟩

theorem a30639 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0765.g30639 ⟨trivial, a30638, trivial⟩

theorem a30640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0766.g30640 ⟨trivial, a30639, trivial, trivial⟩

theorem a30641 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0766.g30641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30642 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0766.g30642 ⟨trivial, trivial, trivial, trivial⟩

theorem a30643 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30643 ⟨trivial, a30642, trivial⟩

theorem a30644 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 182 Block0766.g30644 ⟨trivial, a30643, trivial, trivial, a30641, trivial, trivial, a30640, trivial⟩

theorem a30645 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0766.g30645 ⟨a30644, a30637, a30634, trivial⟩

theorem a30646 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0766.g30646 ⟨trivial, trivial, trivial⟩

theorem a30647 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0766.g30647 ⟨trivial, a30646, trivial, trivial⟩

theorem a30648 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30648 ⟨trivial, a30647, trivial⟩

theorem a30649 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0766.g30649 ⟨trivial, trivial, a30648, trivial⟩

theorem a30650 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0766.g30650 ⟨trivial, trivial, trivial, trivial⟩

theorem a30651 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30651 ⟨trivial, a30650, trivial⟩

theorem a30652 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30652 ⟨trivial, a30651, trivial⟩

theorem a30653 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0766.g30653 ⟨trivial, a30652, a30649, trivial, trivial⟩

theorem a30654 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0766.g30654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0766.g30655 ⟨a30654, trivial, trivial⟩

theorem a30656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30656 ⟨trivial, a30655, trivial⟩

theorem a30657 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0766.g30657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30658 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0766.g30658 ⟨a30657, a30656, trivial, trivial⟩

theorem a30659 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0766.g30659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0766.g30660 ⟨a30659, trivial, trivial⟩

theorem a30661 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30661 ⟨trivial, a30660, trivial⟩

theorem a30662 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0766.g30662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0766.g30663 ⟨a30662, a30661, trivial, trivial⟩

theorem a30664 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30664 ⟨trivial, a30663, trivial⟩

theorem a30665 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0766.g30665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30666 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0766.g30666 ⟨a30665, a30664, a30658, trivial⟩

theorem a30667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0766.g30667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30668 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0766.g30668 ⟨a30667, trivial, trivial, trivial⟩

theorem a30669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0766.g30669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30670 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0766.g30670 ⟨trivial, trivial, trivial, trivial⟩

theorem a30671 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0766.g30671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30672 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0766.g30672 ⟨a30671, trivial, a30670, trivial, trivial, trivial, a30669, trivial⟩

theorem a30673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0766.g30673 ⟨a30672, a30668, trivial⟩

theorem a30674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30674 ⟨trivial, a30673, trivial⟩

theorem a30675 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0766.g30675 ⟨trivial, trivial, trivial⟩

theorem a30676 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0766.g30676 ⟨trivial, trivial, trivial, trivial⟩

theorem a30677 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0766.g30677 ⟨trivial, a30676, trivial⟩

theorem a30678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0766.g30678 ⟨trivial, a30677, trivial, trivial, trivial, trivial, a30675, trivial⟩

theorem a30679 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0766.g30679 ⟨a30678, a30674, trivial, trivial⟩

theorem a30680 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0767.g30680 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30681 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0767.g30681 ⟨a30680, trivial, trivial, trivial⟩

theorem a30682 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0767.g30682 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30683 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0767.g30683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a30682, trivial⟩

theorem a30684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0767.g30684 ⟨a30683, a30681, trivial⟩

theorem a30685 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30685 ⟨trivial, a30684, trivial⟩

theorem a30686 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0767.g30686 ⟨trivial, trivial, trivial, trivial⟩

theorem a30687 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30687 ⟨trivial, a30686, trivial⟩

theorem a30688 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0767.g30688 ⟨trivial, a30687, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0767.g30689 ⟨a30688, a30685, trivial, trivial⟩

theorem a30690 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30690 ⟨trivial, a30689, trivial⟩

theorem a30691 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0767.g30691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30692 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0767.g30692 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30693 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30693 ⟨trivial, a30692, trivial⟩

theorem a30694 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0767.g30694 ⟨trivial, a30693, trivial, trivial, trivial, a30691, trivial⟩

theorem a30695 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0767.g30695 ⟨a30694, a30690, a30679, trivial⟩

theorem a30696 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30696 ⟨trivial, a30695, trivial⟩

theorem a30697 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0767.g30697 ⟨trivial, trivial, trivial, trivial⟩

theorem a30698 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0767.g30698 ⟨a30697, a30696, a30666, trivial⟩

theorem a30699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0767.g30699 ⟨trivial, trivial, trivial⟩

theorem a30700 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0767.g30700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30701 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0767.g30701 ⟨trivial, trivial, trivial, a30700, trivial⟩

theorem a30702 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0767.g30702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30703 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0767.g30703 ⟨trivial, trivial, trivial, trivial⟩

theorem a30704 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30704 ⟨trivial, a30703, trivial⟩

theorem a30705 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30705 ⟨trivial, a30704, trivial⟩

theorem a30706 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0767.g30706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30707 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0767.g30707 ⟨a30706, a30705, a30702, a30701, trivial, trivial, a30699, trivial⟩

theorem a30708 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0767.g30708 ⟨a30707, trivial, trivial⟩

theorem a30709 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0767.g30709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0767.g30710 ⟨a30709, trivial, trivial⟩

theorem a30711 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30711 ⟨trivial, a30710, trivial⟩

theorem a30712 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0767.g30712 ⟨trivial, trivial, trivial, trivial⟩

theorem a30713 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0767.g30713 ⟨trivial, trivial, trivial, trivial⟩

theorem a30714 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30714 ⟨trivial, a30713, trivial⟩

theorem a30715 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0767.g30715 ⟨trivial, a30714, trivial, trivial, trivial, trivial, a30712, trivial⟩

theorem a30716 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0767.g30716 ⟨a30715, a30711, a30708, trivial⟩

theorem a30717 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30717 ⟨trivial, a30716, trivial⟩

theorem a30718 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0767.g30718 ⟨trivial, trivial, trivial, trivial⟩

theorem a30719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 3, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0767.g30719 ⟨trivial, a30718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
