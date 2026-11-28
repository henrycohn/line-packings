module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2264
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2265
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2266
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2267
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0565

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a90560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2264.g90560 ⟨a90559, a90552, trivial⟩

theorem a90561 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2264.g90561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90562 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2264.g90562 ⟨a90561, trivial, trivial⟩

theorem a90563 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2264.g90563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2264.g90564 ⟨a90563, a90562, trivial⟩

theorem a90565 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2264.g90565 ⟨trivial, trivial, trivial⟩

theorem a90566 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90566 ⟨trivial, a90565, trivial⟩

theorem a90567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 3, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2264.g90567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90568 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90568 ⟨trivial, a90567, trivial⟩

theorem a90569 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2264.g90569 ⟨trivial, a90568, trivial, trivial⟩

theorem a90570 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2264.g90570 ⟨a90569, trivial⟩

theorem a90571 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2264.g90571 ⟨trivial, a90570, trivial, trivial⟩

theorem a90572 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2264.g90572 ⟨trivial, trivial, a90571, trivial, trivial⟩

theorem a90573 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2264.g90573 ⟨trivial, trivial, trivial, trivial⟩

theorem a90574 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2264.g90574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90575 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block2264.g90575 ⟨a90574, trivial, a90573, a90572, trivial, trivial, trivial, trivial⟩

theorem a90576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2264.g90576 ⟨a90575, a90566, trivial, trivial, a90564, trivial⟩

theorem a90577 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2264.g90577 ⟨a90576, a90560, trivial⟩

theorem a90578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2264.g90578 ⟨trivial, trivial, trivial⟩

theorem a90579 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2264.g90579 ⟨trivial, trivial, trivial, trivial⟩

theorem a90580 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2264.g90580 ⟨trivial, trivial, a90579, trivial⟩

theorem a90581 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2264.g90581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90582 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90582 ⟨trivial, a90581, trivial⟩

theorem a90583 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2264.g90583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2264.g90584 ⟨a90583, a90582, trivial, trivial, trivial⟩

theorem a90585 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2264.g90585 ⟨a90584, trivial⟩

theorem a90586 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90586 ⟨trivial, a90585, trivial⟩

theorem a90587 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90587 ⟨trivial, a90586, trivial⟩

theorem a90588 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2264.g90588 ⟨trivial, trivial, trivial, trivial⟩

theorem a90589 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2264.g90589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90590 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2264.g90590 ⟨a90589, trivial⟩

theorem a90591 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90591 ⟨trivial, a90590, trivial⟩

theorem a90592 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2264.g90592 ⟨trivial, a90591, trivial, trivial, trivial, a90588, trivial⟩

theorem a90593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2264.g90593 ⟨a90592, a90587, a90580, trivial, trivial⟩

theorem a90594 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2264.g90594 ⟨a90593, a90578, trivial⟩

theorem a90595 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2264.g90595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2264.g90596 ⟨a90595, trivial, trivial⟩

theorem a90597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2264.g90597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90598 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2264.g90598 ⟨a90597, trivial⟩

theorem a90599 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2264.g90599 ⟨trivial, a90598, trivial⟩

theorem a90600 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2265.g90600 ⟨trivial, trivial, a90599, trivial⟩

theorem a90601 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2265.g90601 ⟨trivial, trivial, a90600, trivial, trivial, trivial, trivial, trivial⟩

theorem a90602 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2265.g90602 ⟨a90601, trivial, trivial, a90596, trivial⟩

theorem a90603 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2265.g90603 ⟨a90602, a90594, trivial⟩

theorem a90604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2265.g90604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90605 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2265.g90605 ⟨a90604, trivial, trivial⟩

theorem a90606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2265.g90606 ⟨trivial, trivial, trivial⟩

theorem a90607 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90607 ⟨trivial, a90606, trivial⟩

theorem a90608 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2265.g90608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2265.g90609 ⟨a90608, a90607, a90605, trivial⟩

theorem a90610 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2265.g90610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90611 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2265.g90611 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90612 ⟨trivial, a90611, trivial⟩

theorem a90613 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2265.g90613 ⟨trivial, a90612, trivial, trivial⟩

theorem a90614 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90614 ⟨trivial, a90613, trivial⟩

theorem a90615 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90615 ⟨trivial, a90614, trivial⟩

theorem a90616 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2265.g90616 ⟨trivial, trivial, a90615, trivial⟩

theorem a90617 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2265.g90617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90618 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 110 Block2265.g90618 ⟨a90617, trivial, trivial, a90616, trivial, trivial, trivial, a90610, trivial⟩

theorem a90619 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2265.g90619 ⟨a90618, trivial, trivial, trivial, a90609, trivial⟩

theorem a90620 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2265.g90620 ⟨a90619, a90603, trivial⟩

theorem a90621 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2265.g90621 ⟨trivial, trivial, trivial⟩

theorem a90622 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90622 ⟨trivial, a90621, trivial⟩

theorem a90623 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90623 ⟨trivial, a90622, trivial⟩

theorem a90624 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2265.g90624 ⟨a90623, a90620, trivial⟩

theorem a90625 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2265.g90625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90626 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2265.g90626 ⟨trivial, trivial, a90625, trivial⟩

theorem a90627 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2265.g90627 ⟨trivial, a90626, trivial, trivial, trivial⟩

theorem a90628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2265.g90628 ⟨a90627, trivial, trivial⟩

theorem a90629 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2265.g90629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90630 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2265.g90630 ⟨a90629, a90628, trivial⟩

theorem a90631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2265.g90631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2265.g90632 ⟨a90631, trivial, trivial⟩

theorem a90633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90633 ⟨trivial, a90632, trivial⟩

theorem a90634 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90634 ⟨trivial, a90633, trivial⟩

theorem a90635 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2265.g90635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2265.g90636 ⟨a90635, a90634, a90630, trivial⟩

theorem a90637 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2265.g90637 ⟨trivial, trivial, trivial⟩

theorem a90638 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90638 ⟨trivial, a90637, trivial⟩

theorem a90639 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2265.g90639 ⟨trivial, a90638, trivial⟩

theorem a90640 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2266.g90640 ⟨trivial, a90639, trivial, trivial⟩

theorem a90641 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2266.g90641 ⟨trivial, trivial, a90640, trivial, trivial⟩

theorem a90642 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2266.g90642 ⟨trivial, trivial, trivial⟩

theorem a90643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2266.g90643 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2266.g90644 ⟨a90643, trivial, trivial⟩

theorem a90645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90645 ⟨trivial, a90644, trivial⟩

theorem a90646 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2266.g90646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90647 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2266.g90647 ⟨a90646, a90645, trivial⟩

theorem a90648 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90648 ⟨trivial, a90647, trivial⟩

theorem a90649 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2266.g90649 ⟨trivial, a90648, a90642, trivial⟩

theorem a90650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2266.g90650 ⟨trivial, trivial, trivial⟩

theorem a90651 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90651 ⟨trivial, trivial, trivial, trivial⟩

theorem a90652 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2266.g90652 ⟨trivial, trivial, a90651, trivial⟩

theorem a90653 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2266.g90653 ⟨trivial, a90652, trivial, trivial, trivial⟩

theorem a90654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2266.g90654 ⟨a90653, a90650, trivial⟩

theorem a90655 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2266.g90655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90656 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2266.g90656 ⟨a90655, a90654, trivial⟩

theorem a90657 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2266.g90657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90658 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2266.g90658 ⟨a90657, trivial, trivial⟩

theorem a90659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90659 ⟨trivial, a90658, trivial⟩

theorem a90660 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90660 ⟨trivial, a90659, trivial⟩

theorem a90661 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2266.g90661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90662 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2266.g90662 ⟨a90661, a90660, a90656, trivial⟩

theorem a90663 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90663 ⟨trivial, a90662, trivial⟩

theorem a90664 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90664 ⟨trivial, trivial, trivial, trivial⟩

theorem a90665 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2266.g90665 ⟨trivial, trivial, trivial⟩

theorem a90666 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2266.g90666 ⟨trivial, a90665, trivial, a90664, trivial⟩

theorem a90667 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90667 ⟨trivial, trivial, trivial, trivial⟩

theorem a90668 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90668 ⟨trivial, trivial, trivial, trivial⟩

theorem a90669 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2266.g90669 ⟨trivial, trivial, trivial⟩

theorem a90670 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2266.g90670 ⟨trivial, a90669, a90668, trivial⟩

theorem a90671 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90671 ⟨trivial, a90670, trivial⟩

theorem a90672 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2266.g90672 ⟨trivial, a90671, a90667, trivial⟩

theorem a90673 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2266.g90673 ⟨trivial, trivial, a90672, trivial, trivial⟩

theorem a90674 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90674 ⟨trivial, trivial, trivial, trivial⟩

theorem a90675 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90675 ⟨trivial, a90674, trivial⟩

theorem a90676 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2266.g90676 ⟨trivial, a90675, trivial, trivial⟩

theorem a90677 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90677 ⟨trivial, trivial, trivial, trivial⟩

theorem a90678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2266.g90678 ⟨trivial, trivial, trivial, trivial⟩

theorem a90679 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2266.g90679 ⟨trivial, a90678, trivial⟩

theorem a90680 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2267.g90680 ⟨trivial, a90679, trivial, a90677, trivial⟩

theorem a90681 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90681 ⟨trivial, a90680, trivial⟩

theorem a90682 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2267.g90682 ⟨trivial, trivial, trivial⟩

theorem a90683 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2267.g90683 ⟨trivial, a90682, trivial, trivial⟩

theorem a90684 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 447 Block2267.g90684 ⟨trivial, trivial, a90683, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90685 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2267.g90685 ⟨a90684, a90681, a90676, a90673, trivial, trivial, trivial, trivial, a90666, trivial⟩

theorem a90686 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2267.g90686 ⟨a90685, a90663, a90649, a90641, trivial, trivial, a90636, trivial⟩

theorem a90687 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2267.g90687 ⟨a90686, a90624, a90577, trivial⟩

theorem a90688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2267.g90688 ⟨trivial, trivial, trivial⟩

theorem a90689 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2267.g90689 ⟨a90688, trivial⟩

theorem a90690 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2267.g90690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90691 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2267.g90691 ⟨a90690, a90689, trivial, trivial⟩

theorem a90692 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90692 ⟨trivial, a90691, trivial⟩

theorem a90693 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2267.g90693 ⟨a90692, a90687, trivial⟩

theorem a90694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2267.g90694 ⟨trivial, trivial, trivial⟩

theorem a90695 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2267.g90695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90696 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2267.g90696 ⟨a90695, a90694, trivial⟩

theorem a90697 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2267.g90697 ⟨trivial, trivial, trivial⟩

theorem a90698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90698 ⟨trivial, a90697, trivial⟩

theorem a90699 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2267.g90699 ⟨trivial, trivial, trivial, trivial⟩

theorem a90700 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90700 ⟨trivial, a90699, trivial⟩

theorem a90701 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90701 ⟨trivial, a90700, trivial⟩

theorem a90702 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2267.g90702 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90703 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2267.g90703 ⟨a90702, a90701, trivial⟩

theorem a90704 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90704 ⟨trivial, a90703, trivial⟩

theorem a90705 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2267.g90705 ⟨trivial, a90704, trivial, a90698, trivial⟩

theorem a90706 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2267.g90706 ⟨trivial, trivial, trivial, trivial⟩

theorem a90707 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2267.g90707 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2267.g90708 ⟨a90707, a90706, trivial⟩

theorem a90709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2267.g90709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90710 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2267.g90710 ⟨a90709, a90708, trivial⟩

theorem a90711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2267.g90711 ⟨trivial, trivial, trivial, trivial⟩

theorem a90712 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2267.g90712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90713 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2267.g90713 ⟨a90712, trivial, trivial, trivial, trivial, a90711, trivial⟩

theorem a90714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2267.g90714 ⟨a90713, a90710, trivial⟩

theorem a90715 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90715 ⟨trivial, a90714, trivial⟩

theorem a90716 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2267.g90716 ⟨trivial, trivial, trivial, trivial⟩

theorem a90717 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2267.g90717 ⟨trivial, trivial, trivial, trivial⟩

theorem a90718 : GoodAt (mkPar 12 5) tab12 [2, 5, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2267.g90718 ⟨trivial, a90717, trivial⟩

theorem a90719 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 6, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2267.g90719 ⟨trivial, a90718, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
