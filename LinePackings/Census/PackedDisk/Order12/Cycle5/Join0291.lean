module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1164
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1165
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1166
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1167
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0290

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a46560 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1164.g46560 ⟨trivial, a46559, trivial⟩

theorem a46561 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1164.g46561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46562 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1164.g46562 ⟨trivial, trivial, trivial, trivial⟩

theorem a46563 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1164.g46563 ⟨trivial, a46562, trivial⟩

theorem a46564 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1164.g46564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46565 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1164.g46565 ⟨a46564, a46563, trivial, trivial, trivial, trivial, a46561, trivial⟩

theorem a46566 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1164.g46566 ⟨a46565, a46560, trivial, trivial, a46553, trivial⟩

theorem a46567 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1164.g46567 ⟨a46566, a46550, trivial⟩

theorem a46568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1164.g46568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1164.g46569 ⟨a46568, trivial, trivial⟩

theorem a46570 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1164.g46570 ⟨trivial, a46569, trivial⟩

theorem a46571 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1164.g46571 ⟨a46570, trivial⟩

theorem a46572 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1164.g46572 ⟨trivial, trivial, trivial, trivial⟩

theorem a46573 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1164.g46573 ⟨a46572, a46571, trivial⟩

theorem a46574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1164.g46574 ⟨trivial, trivial, trivial, trivial⟩

theorem a46575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1164.g46575 ⟨trivial, a46574, trivial⟩

theorem a46576 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1164.g46576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46577 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1164.g46577 ⟨a46576, a46575, trivial, trivial⟩

theorem a46578 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1164.g46578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1164.g46579 ⟨a46578, a46577, trivial⟩

theorem a46580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1164.g46580 ⟨a46579, trivial⟩

theorem a46581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1164.g46581 ⟨trivial, a46580, trivial, trivial⟩

theorem a46582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1164.g46582 ⟨a46581, trivial⟩

theorem a46583 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1164.g46583 ⟨a46582, trivial⟩

theorem a46584 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1164.g46584 ⟨trivial, trivial, trivial, trivial⟩

theorem a46585 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1164.g46585 ⟨trivial, a46584, trivial⟩

theorem a46586 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1164.g46586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46587 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1164.g46587 ⟨a46586, trivial⟩

theorem a46588 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1164.g46588 ⟨trivial, a46587, trivial, trivial, trivial, trivial⟩

theorem a46589 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1164.g46589 ⟨a46588, a46585, trivial, trivial, trivial⟩

theorem a46590 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1164.g46590 ⟨a46589, trivial, trivial⟩

theorem a46591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1164.g46591 ⟨a46590, a46583, trivial⟩

theorem a46592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1164.g46592 ⟨trivial, trivial, trivial⟩

theorem a46593 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1164.g46593 ⟨trivial, trivial, trivial, trivial⟩

theorem a46594 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1164.g46594 ⟨trivial, a46593, trivial⟩

theorem a46595 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1164.g46595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46596 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1164.g46596 ⟨a46595, a46594, trivial, trivial, trivial, trivial⟩

theorem a46597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1164.g46597 ⟨a46596, trivial, trivial, a46592, trivial⟩

theorem a46598 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1164.g46598 ⟨a46597, a46591, trivial⟩

theorem a46599 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1164.g46599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46600 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1165.g46600 ⟨a46599, trivial, trivial⟩

theorem a46601 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1165.g46601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46602 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1165.g46602 ⟨a46601, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1165.g46603 ⟨a46602, trivial, a46600, trivial⟩

theorem a46604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1165.g46604 ⟨trivial, trivial, trivial, trivial⟩

theorem a46605 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1165.g46605 ⟨a46604, trivial, trivial⟩

theorem a46606 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1165.g46606 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46607 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1165.g46607 ⟨a46606, a46605, trivial⟩

theorem a46608 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1165.g46608 ⟨trivial, trivial, trivial, trivial⟩

theorem a46609 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46609 ⟨trivial, a46608, trivial⟩

theorem a46610 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1165.g46610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46611 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1165.g46611 ⟨a46610, a46609, trivial, trivial, trivial, trivial⟩

theorem a46612 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1165.g46612 ⟨a46611, a46607, trivial⟩

theorem a46613 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46613 ⟨trivial, a46612, trivial⟩

theorem a46614 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1165.g46614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46615 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1165.g46615 ⟨trivial, trivial, trivial, trivial⟩

theorem a46616 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1165.g46616 ⟨trivial, trivial, a46615, trivial⟩

theorem a46617 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46617 ⟨trivial, a46616, trivial⟩

theorem a46618 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1165.g46618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46619 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46619 ⟨trivial, a46618, trivial⟩

theorem a46620 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1165.g46620 ⟨trivial, a46619, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46621 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1165.g46621 ⟨a46620, a46617, trivial, trivial, trivial, trivial, a46614, trivial⟩

theorem a46622 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1165.g46622 ⟨a46621, a46613, trivial, trivial, a46603, trivial⟩

theorem a46623 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1165.g46623 ⟨a46622, a46598, trivial⟩

theorem a46624 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1165.g46624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46625 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1165.g46625 ⟨a46624, trivial, trivial⟩

theorem a46626 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46626 ⟨trivial, a46625, trivial⟩

theorem a46627 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1165.g46627 ⟨a46626, a46623, trivial⟩

theorem a46628 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1165.g46628 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46629 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1165.g46629 ⟨a46628, trivial, trivial⟩

theorem a46630 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1165.g46630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46631 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1165.g46631 ⟨a46630, trivial, trivial⟩

theorem a46632 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46632 ⟨trivial, a46631, trivial⟩

theorem a46633 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1165.g46633 ⟨trivial, a46632, trivial, a46629, trivial⟩

theorem a46634 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1165.g46634 ⟨a46633, a46627, a46573, a46567, trivial⟩

theorem a46635 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1165.g46635 ⟨trivial, trivial, trivial⟩

theorem a46636 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1165.g46636 ⟨trivial, a46635, trivial⟩

theorem a46637 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1165.g46637 ⟨a46636, trivial⟩

theorem a46638 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1165.g46638 ⟨a46637, trivial⟩

theorem a46639 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1165.g46639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46640 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1166.g46640 ⟨a46639, trivial, trivial, trivial, trivial, trivial⟩

theorem a46641 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1166.g46641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46642 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46642 ⟨trivial, a46641, trivial⟩

theorem a46643 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46643 ⟨trivial, a46642, trivial⟩

theorem a46644 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1166.g46644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46645 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1166.g46645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a46644, trivial⟩

theorem a46646 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1166.g46646 ⟨a46645, a46643, trivial, a46640, trivial⟩

theorem a46647 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46647 ⟨trivial, a46646, trivial⟩

theorem a46648 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1166.g46648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46649 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1166.g46649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46650 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46650 ⟨trivial, a46649, trivial⟩

theorem a46651 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1166.g46651 ⟨trivial, a46650, trivial, trivial, trivial, trivial, trivial, a46648, trivial⟩

theorem a46652 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1166.g46652 ⟨a46651, a46647, trivial, trivial, trivial⟩

theorem a46653 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1166.g46653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46654 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46654 ⟨trivial, a46653, trivial⟩

theorem a46655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1166.g46655 ⟨trivial, a46654, trivial, trivial, trivial, trivial⟩

theorem a46656 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1166.g46656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46657 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46657 ⟨trivial, a46656, trivial⟩

theorem a46658 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1166.g46658 ⟨trivial, a46657, trivial, trivial, trivial, trivial⟩

theorem a46659 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46659 ⟨trivial, a46658, trivial⟩

theorem a46660 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1166.g46660 ⟨trivial, a46659, trivial, trivial, trivial, a46655, trivial⟩

theorem a46661 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1166.g46661 ⟨a46660, a46652, trivial⟩

theorem a46662 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1166.g46662 ⟨a46661, trivial⟩

theorem a46663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1166.g46663 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46664 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46664 ⟨trivial, a46663, trivial⟩

theorem a46665 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1166.g46665 ⟨trivial, a46664, trivial, trivial, trivial⟩

theorem a46666 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46666 ⟨trivial, a46665, trivial⟩

theorem a46667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1166.g46667 ⟨a46666, trivial⟩

theorem a46668 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1166.g46668 ⟨a46667, a46662, trivial, trivial⟩

theorem a46669 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1166.g46669 ⟨a46668, trivial⟩

theorem a46670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1166.g46670 ⟨a46669, trivial⟩

theorem a46671 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1166.g46671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46672 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1166.g46672 ⟨a46671, trivial, trivial, trivial⟩

theorem a46673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46673 ⟨trivial, a46672, trivial⟩

theorem a46674 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46674 ⟨trivial, a46673, trivial⟩

theorem a46675 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1166.g46675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46676 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1166.g46676 ⟨a46675, a46674, trivial, trivial⟩

theorem a46677 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1166.g46677 ⟨trivial, a46676, trivial⟩

theorem a46678 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1166.g46678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1166.g46679 ⟨trivial, trivial, a46678, trivial⟩

theorem a46680 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46680 ⟨trivial, a46679, trivial⟩

theorem a46681 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1167.g46681 ⟨trivial, a46680, trivial, trivial, trivial⟩

theorem a46682 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1167.g46682 ⟨a46681, trivial⟩

theorem a46683 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1167.g46683 ⟨trivial, a46682, trivial, trivial, trivial, trivial, trivial⟩

theorem a46684 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1167.g46684 ⟨a46683, a46677, trivial, trivial, trivial⟩

theorem a46685 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1167.g46685 ⟨a46684, trivial, trivial⟩

theorem a46686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1167.g46686 ⟨a46685, a46670, trivial⟩

theorem a46687 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1167.g46687 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46688 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1167.g46688 ⟨trivial, trivial, trivial, trivial, trivial, a46687, trivial⟩

theorem a46689 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1167.g46689 ⟨trivial, trivial, a46688, trivial⟩

theorem a46690 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1167.g46690 ⟨a46689, trivial⟩

theorem a46691 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1167.g46691 ⟨trivial, a46690, trivial, trivial, trivial, trivial⟩

theorem a46692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1167.g46692 ⟨a46691, trivial, trivial, trivial⟩

theorem a46693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1167.g46693 ⟨a46692, trivial, trivial⟩

theorem a46694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46694 ⟨trivial, a46693, trivial⟩

theorem a46695 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1167.g46695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46696 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46696 ⟨trivial, a46695, trivial⟩

theorem a46697 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46697 ⟨trivial, a46696, trivial⟩

theorem a46698 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1167.g46698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46699 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1167.g46699 ⟨a46698, a46697, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1167.g46700 ⟨a46699, trivial, trivial, trivial, trivial⟩

theorem a46701 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1167.g46701 ⟨a46700, a46694, trivial⟩

theorem a46702 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1167.g46702 ⟨trivial, trivial, trivial, trivial⟩

theorem a46703 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1167.g46703 ⟨trivial, trivial, trivial⟩

theorem a46704 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46704 ⟨trivial, a46703, trivial⟩

theorem a46705 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1167.g46705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46706 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1167.g46706 ⟨a46705, a46704, trivial, trivial, a46702, trivial⟩

theorem a46707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1167.g46707 ⟨a46706, a46701, trivial⟩

theorem a46708 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1167.g46708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46709 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46709 ⟨trivial, a46708, trivial⟩

theorem a46710 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1167.g46710 ⟨a46709, trivial⟩

theorem a46711 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1167.g46711 ⟨trivial, a46710, trivial, trivial, trivial, trivial⟩

theorem a46712 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1167.g46712 ⟨a46711, trivial, trivial, trivial⟩

theorem a46713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1167.g46713 ⟨a46712, trivial, trivial⟩

theorem a46714 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1167.g46714 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46715 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1167.g46715 ⟨trivial, a46714, trivial⟩

theorem a46716 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1167.g46716 ⟨trivial, a46715, trivial, trivial, trivial, trivial, trivial⟩

theorem a46717 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1167.g46717 ⟨a46716, trivial, trivial, trivial⟩

theorem a46718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1167.g46718 ⟨a46717, a46713, trivial⟩

theorem a46719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1167.g46719 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
