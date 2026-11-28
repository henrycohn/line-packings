module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2364
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2365
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2366
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2367
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0590

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a94560 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94560 ⟨trivial, a94559, trivial⟩

theorem a94561 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2364.g94561 ⟨trivial, trivial, trivial, trivial⟩

theorem a94562 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2364.g94562 ⟨trivial, trivial, trivial, trivial⟩

theorem a94563 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2364.g94563 ⟨trivial, trivial, trivial, trivial⟩

theorem a94564 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2364.g94564 ⟨trivial, trivial, a94563, trivial⟩

theorem a94565 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94565 ⟨trivial, a94564, trivial⟩

theorem a94566 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2364.g94566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94567 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2364.g94567 ⟨a94566, a94565, trivial, trivial, trivial⟩

theorem a94568 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94568 ⟨trivial, a94567, trivial⟩

theorem a94569 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 174 Block2364.g94569 ⟨trivial, a94568, trivial, a94562, trivial, trivial, trivial, a94561, trivial⟩

theorem a94570 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2364.g94570 ⟨a94569, a94560, a94540, a94537, trivial, trivial, a94528, trivial⟩

theorem a94571 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2364.g94571 ⟨a94570, a94518, trivial, trivial⟩

theorem a94572 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2364.g94572 ⟨trivial, trivial, trivial⟩

theorem a94573 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2364.g94573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94574 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94574 ⟨trivial, a94573, trivial⟩

theorem a94575 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2364.g94575 ⟨trivial, trivial, trivial, trivial, trivial, a94574, trivial⟩

theorem a94576 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2364.g94576 ⟨a94575, a94572, trivial, trivial⟩

theorem a94577 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2364.g94577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94578 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2364.g94578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a94577, trivial⟩

theorem a94579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2364.g94579 ⟨a94578, trivial, a94576, trivial⟩

theorem a94580 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2364.g94580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94581 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2364.g94581 ⟨a94580, trivial, trivial⟩

theorem a94582 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94582 ⟨trivial, a94581, trivial⟩

theorem a94583 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2364.g94583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94584 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2364.g94584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94585 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2364.g94585 ⟨a94584, a94583, trivial⟩

theorem a94586 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94586 ⟨trivial, a94585, trivial⟩

theorem a94587 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94587 ⟨trivial, a94586, trivial⟩

theorem a94588 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2364.g94588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94589 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2364.g94589 ⟨a94588, a94587, trivial⟩

theorem a94590 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2364.g94590 ⟨trivial, trivial, trivial, trivial⟩

theorem a94591 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2364.g94591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94592 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2364.g94592 ⟨a94591, a94590, trivial⟩

theorem a94593 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2364.g94593 ⟨a94592, trivial⟩

theorem a94594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2364.g94594 ⟨trivial, trivial, trivial, trivial⟩

theorem a94595 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2364.g94595 ⟨trivial, trivial, a94594, trivial, trivial⟩

theorem a94596 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2364.g94596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94597 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2364.g94597 ⟨trivial, a94596, trivial⟩

theorem a94598 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2364.g94598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94599 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2364.g94599 ⟨a94598, a94597, trivial, a94595, trivial⟩

theorem a94600 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2365.g94600 ⟨trivial, trivial, trivial, trivial⟩

theorem a94601 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94601 ⟨trivial, a94600, trivial⟩

theorem a94602 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94602 ⟨trivial, a94601, trivial⟩

theorem a94603 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94603 ⟨trivial, a94602, trivial⟩

theorem a94604 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2365.g94604 ⟨trivial, trivial, trivial⟩

theorem a94605 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94605 ⟨trivial, a94604, trivial⟩

theorem a94606 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2365.g94606 ⟨trivial, trivial, trivial, trivial⟩

theorem a94607 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2365.g94607 ⟨trivial, trivial, a94606, trivial⟩

theorem a94608 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2365.g94608 ⟨a94607, trivial⟩

theorem a94609 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2365.g94609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94610 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2365.g94610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a94609, trivial⟩

theorem a94611 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2365.g94611 ⟨a94610, a94608, a94605, a94603, trivial, trivial, trivial, trivial, a94599, trivial⟩

theorem a94612 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2365.g94612 ⟨a94611, a94593, a94589, a94582, trivial, trivial, a94579, trivial⟩

theorem a94613 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2365.g94613 ⟨a94612, trivial, trivial⟩

theorem a94614 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94614 ⟨trivial, a94613, trivial⟩

theorem a94615 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2365.g94615 ⟨trivial, trivial, trivial, trivial⟩

theorem a94616 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2365.g94616 ⟨trivial, trivial, trivial⟩

theorem a94617 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2365.g94617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94618 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 110 Block2365.g94618 ⟨a94617, trivial, trivial, a94616, trivial, trivial, trivial, a94615, trivial⟩

theorem a94619 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2365.g94619 ⟨a94618, trivial, trivial, trivial⟩

theorem a94620 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2365.g94620 ⟨trivial, trivial, trivial, trivial⟩

theorem a94621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2365.g94621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2365.g94622 ⟨a94621, a94620, trivial⟩

theorem a94623 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94623 ⟨trivial, a94622, trivial⟩

theorem a94624 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2365.g94624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2365.g94625 ⟨a94624, a94623, trivial, trivial⟩

theorem a94626 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94626 ⟨trivial, a94625, trivial⟩

theorem a94627 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94627 ⟨trivial, a94626, trivial⟩

theorem a94628 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94628 ⟨trivial, a94627, trivial⟩

theorem a94629 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2365.g94629 ⟨trivial, trivial, trivial⟩

theorem a94630 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94630 ⟨trivial, a94629, trivial⟩

theorem a94631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2365.g94631 ⟨trivial, a94630, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94632 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2365.g94632 ⟨a94631, trivial, trivial⟩

theorem a94633 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94633 ⟨trivial, a94632, trivial⟩

theorem a94634 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94634 ⟨trivial, a94633, trivial⟩

theorem a94635 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2365.g94635 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2365.g94636 ⟨a94635, trivial, trivial, trivial⟩

theorem a94637 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2365.g94637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2365.g94638 ⟨a94637, a94636, trivial⟩

theorem a94639 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2365.g94639 ⟨trivial, a94638, trivial⟩

theorem a94640 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94640 ⟨trivial, trivial, trivial, trivial⟩

theorem a94641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2366.g94641 ⟨trivial, trivial, a94640, trivial⟩

theorem a94642 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94642 ⟨trivial, trivial, trivial, trivial⟩

theorem a94643 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94643 ⟨trivial, trivial, trivial, trivial⟩

theorem a94644 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2366.g94644 ⟨trivial, trivial, a94643, trivial⟩

theorem a94645 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94645 ⟨trivial, a94644, trivial⟩

theorem a94646 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2366.g94646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94647 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2366.g94647 ⟨a94646, a94645, trivial, a94642, trivial, trivial, trivial, a94641, trivial⟩

theorem a94648 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2366.g94648 ⟨a94647, a94639, trivial, trivial⟩

theorem a94649 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94649 ⟨trivial, a94648, trivial⟩

theorem a94650 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2366.g94650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94651 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2366.g94651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94652 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94652 ⟨trivial, a94651, trivial⟩

theorem a94653 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94653 ⟨trivial, a94652, trivial⟩

theorem a94654 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94654 ⟨trivial, a94653, trivial⟩

theorem a94655 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94655 ⟨trivial, trivial, trivial, trivial⟩

theorem a94656 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94656 ⟨trivial, a94655, trivial⟩

theorem a94657 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2366.g94657 ⟨trivial, a94656, trivial, trivial, trivial⟩

theorem a94658 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94658 ⟨trivial, a94657, trivial⟩

theorem a94659 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 350 Block2366.g94659 ⟨trivial, a94658, trivial, a94654, trivial, trivial, trivial, trivial, a94650, trivial⟩

theorem a94660 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2366.g94660 ⟨a94659, a94649, a94634, a94628, trivial, trivial, a94619, trivial⟩

theorem a94661 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2366.g94661 ⟨a94660, a94614, trivial, trivial⟩

theorem a94662 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94662 ⟨trivial, trivial, trivial, trivial⟩

theorem a94663 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94663 ⟨trivial, a94662, trivial⟩

theorem a94664 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2366.g94664 ⟨a94663, a94661, trivial⟩

theorem a94665 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2366.g94665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94666 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2366.g94666 ⟨a94665, trivial, trivial⟩

theorem a94667 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94667 ⟨trivial, a94666, trivial⟩

theorem a94668 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2366.g94668 ⟨trivial, a94667, trivial, trivial, trivial⟩

theorem a94669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94669 ⟨trivial, trivial, trivial, trivial⟩

theorem a94670 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94670 ⟨trivial, trivial, trivial, trivial⟩

theorem a94671 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2366.g94671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94672 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 110 Block2366.g94672 ⟨a94671, trivial, trivial, a94670, trivial, trivial, trivial, a94669, trivial⟩

theorem a94673 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2366.g94673 ⟨a94672, trivial, trivial⟩

theorem a94674 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94674 ⟨trivial, a94673, trivial⟩

theorem a94675 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94675 ⟨trivial, trivial, trivial, trivial⟩

theorem a94676 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2366.g94676 ⟨trivial, a94675, trivial⟩

theorem a94677 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2366.g94677 ⟨trivial, a94676, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2366.g94678 ⟨a94677, a94674, a94668, trivial, trivial⟩

theorem a94679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2366.g94679 ⟨trivial, trivial, trivial, trivial⟩

theorem a94680 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2367.g94680 ⟨trivial, trivial, trivial, trivial⟩

theorem a94681 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2367.g94681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94682 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 110 Block2367.g94682 ⟨a94681, trivial, trivial, a94680, trivial, trivial, trivial, a94679, trivial⟩

theorem a94683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2367.g94683 ⟨a94682, trivial, trivial, trivial⟩

theorem a94684 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94684 ⟨trivial, a94683, trivial⟩

theorem a94685 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2367.g94685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94686 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94686 ⟨trivial, a94685, trivial⟩

theorem a94687 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2367.g94687 ⟨trivial, a94686, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94688 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2367.g94688 ⟨a94687, a94684, trivial, trivial, trivial⟩

theorem a94689 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94689 ⟨trivial, a94688, trivial⟩

theorem a94690 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2367.g94690 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94691 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2367.g94691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94692 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94692 ⟨trivial, a94691, trivial⟩

theorem a94693 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2367.g94693 ⟨trivial, a94692, trivial, trivial, trivial, trivial⟩

theorem a94694 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94694 ⟨trivial, a94693, trivial⟩

theorem a94695 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2367.g94695 ⟨trivial, a94694, trivial, trivial, trivial, trivial, trivial, a94690, trivial⟩

theorem a94696 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2367.g94696 ⟨a94695, a94689, trivial, trivial, trivial, a94678, trivial⟩

theorem a94697 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2367.g94697 ⟨a94696, a94664, a94571, trivial⟩

theorem a94698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2367.g94698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2367.g94699 ⟨a94698, trivial, trivial⟩

theorem a94700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94700 ⟨trivial, a94699, trivial⟩

theorem a94701 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2367.g94701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94702 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2367.g94702 ⟨a94701, a94700, trivial, trivial⟩

theorem a94703 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2367.g94703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2367.g94704 ⟨a94703, trivial, trivial⟩

theorem a94705 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94705 ⟨trivial, a94704, trivial⟩

theorem a94706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2367.g94706 ⟨trivial, a94705, trivial, trivial⟩

theorem a94707 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94707 ⟨trivial, a94706, trivial⟩

theorem a94708 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2367.g94708 ⟨trivial, a94707, a94702, trivial⟩

theorem a94709 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94709 ⟨trivial, a94708, trivial⟩

theorem a94710 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2367.g94710 ⟨a94709, a94697, trivial⟩

theorem a94711 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2367.g94711 ⟨trivial, trivial, trivial, trivial⟩

theorem a94712 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2367.g94712 ⟨trivial, trivial, a94711, trivial⟩

theorem a94713 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2367.g94713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94714 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2367.g94714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94715 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2367.g94715 ⟨trivial, trivial, trivial⟩

theorem a94716 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2367.g94716 ⟨trivial, a94715, trivial⟩

theorem a94717 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2367.g94717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94718 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2367.g94718 ⟨a94717, a94716, a94714, a94713, trivial, trivial, a94712, trivial⟩

theorem a94719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2367.g94719 ⟨a94718, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
