module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2164
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2165
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2166
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2167
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0539
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0540

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a86560 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2164.g86560 ⟨trivial, a86559, trivial, trivial⟩

theorem a86561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2164.g86561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86562 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86562 ⟨trivial, a86561, trivial⟩

theorem a86563 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2164.g86563 ⟨trivial, a86562, trivial, trivial⟩

theorem a86564 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86564 ⟨trivial, a86563, trivial⟩

theorem a86565 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2164.g86565 ⟨trivial, a86564, trivial, trivial, a86560, trivial⟩

theorem a86566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2164.g86566 ⟨a86565, a86557, trivial⟩

theorem a86567 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86567 ⟨trivial, a86566, trivial⟩

theorem a86568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2164.g86568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2164.g86569 ⟨a86568, trivial, trivial⟩

theorem a86570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2164.g86570 ⟨trivial, trivial, a86569, trivial⟩

theorem a86571 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2164.g86571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2164.g86572 ⟨a86571, trivial, trivial, trivial, trivial⟩

theorem a86573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86573 ⟨trivial, a86572, trivial⟩

theorem a86574 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2164.g86574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86575 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2164.g86575 ⟨a86574, a86573, trivial, trivial⟩

theorem a86576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2164.g86576 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86577 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86577 ⟨trivial, a86576, trivial⟩

theorem a86578 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2164.g86578 ⟨trivial, a86577, trivial, trivial⟩

theorem a86579 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86579 ⟨trivial, a86578, trivial⟩

theorem a86580 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2164.g86580 ⟨trivial, a86579, a86575, trivial⟩

theorem a86581 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86581 ⟨trivial, a86580, trivial⟩

theorem a86582 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2164.g86582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86583 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2164.g86583 ⟨a86582, a86581, trivial, trivial, trivial, a86570, trivial⟩

theorem a86584 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2164.g86584 ⟨a86583, a86567, a86544, trivial⟩

theorem a86585 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86585 ⟨trivial, a86584, trivial⟩

theorem a86586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2164.g86586 ⟨trivial, trivial, trivial⟩

theorem a86587 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86587 ⟨trivial, a86586, trivial⟩

theorem a86588 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2164.g86588 ⟨trivial, a86587, trivial, trivial⟩

theorem a86589 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2164.g86589 ⟨trivial, trivial, trivial, trivial⟩

theorem a86590 : GoodAt (mkPar 12 5) tab12 [3, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2164.g86590 ⟨a86589, trivial⟩

theorem a86591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2164.g86591 ⟨trivial, trivial, trivial, trivial⟩

theorem a86592 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86592 ⟨trivial, a86591, trivial⟩

theorem a86593 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2164.g86593 ⟨trivial, a86592, trivial, trivial⟩

theorem a86594 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2164.g86594 ⟨trivial, trivial, trivial, trivial⟩

theorem a86595 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2164.g86595 ⟨trivial, trivial, a86594, trivial⟩

theorem a86596 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2164.g86596 ⟨trivial, a86595, trivial⟩

theorem a86597 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2164.g86597 ⟨trivial, a86596, trivial, a86593, trivial⟩

theorem a86598 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2164.g86598 ⟨a86597, trivial⟩

theorem a86599 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2164.g86599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86600 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2165.g86600 ⟨a86599, trivial, trivial, trivial⟩

theorem a86601 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2165.g86601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86602 ⟨trivial, a86601, trivial⟩

theorem a86603 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86603 ⟨trivial, a86602, trivial⟩

theorem a86604 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2165.g86604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2165.g86605 ⟨a86604, a86603, trivial, trivial⟩

theorem a86606 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86606 ⟨trivial, a86605, trivial⟩

theorem a86607 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2165.g86607 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86608 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2165.g86608 ⟨a86607, a86606, a86600, trivial⟩

theorem a86609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2165.g86609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86610 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2165.g86610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86611 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86611 ⟨trivial, a86610, trivial⟩

theorem a86612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2165.g86612 ⟨trivial, a86611, a86609, trivial⟩

theorem a86613 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2165.g86613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86614 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2165.g86614 ⟨a86613, a86612, trivial, trivial⟩

theorem a86615 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2165.g86615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86616 ⟨trivial, a86615, trivial⟩

theorem a86617 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86617 ⟨trivial, a86616, trivial⟩

theorem a86618 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2165.g86618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2165.g86619 ⟨a86618, a86617, trivial, trivial⟩

theorem a86620 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86620 ⟨trivial, a86619, trivial⟩

theorem a86621 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2165.g86621 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86622 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2165.g86622 ⟨a86621, a86620, a86614, trivial⟩

theorem a86623 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86623 ⟨trivial, a86622, trivial⟩

theorem a86624 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2165.g86624 ⟨trivial, trivial, trivial, trivial⟩

theorem a86625 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2165.g86625 ⟨a86624, trivial⟩

theorem a86626 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2165.g86626 ⟨a86625, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86627 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2165.g86627 ⟨a86626, a86623, trivial, a86608, trivial⟩

theorem a86628 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2165.g86628 ⟨a86627, trivial⟩

theorem a86629 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2165.g86629 ⟨trivial, trivial, trivial, trivial⟩

theorem a86630 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2165.g86630 ⟨a86629, trivial⟩

theorem a86631 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2165.g86631 ⟨a86630, a86628, a86598, a86590, trivial, trivial, a86588, trivial⟩

theorem a86632 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2165.g86632 ⟨a86631, a86585, a86530, a86514, trivial, a86501, trivial⟩

theorem a86633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2165.g86633 ⟨a86632, a86481, a86325, trivial, trivial⟩

theorem a86634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2165.g86634 ⟨a86633, a86298, trivial⟩

theorem a86635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2165.g86635 ⟨trivial, trivial, trivial⟩

theorem a86636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2165.g86636 ⟨trivial, a86635, trivial⟩

theorem a86637 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2165.g86637 ⟨trivial, trivial, trivial⟩

theorem a86638 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2165.g86638 ⟨trivial, trivial, trivial, trivial, a86637, trivial⟩

theorem a86639 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2165.g86639 ⟨a86638, a86636, trivial, trivial⟩

theorem a86640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2166.g86640 ⟨trivial, trivial, trivial⟩

theorem a86641 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86641 ⟨trivial, a86640, trivial⟩

theorem a86642 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2166.g86642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2166.g86643 ⟨a86642, a86641, trivial, trivial, trivial⟩

theorem a86644 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2166.g86644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86645 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86645 ⟨trivial, a86644, trivial⟩

theorem a86646 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2166.g86646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86647 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2166.g86647 ⟨a86646, a86645, trivial, trivial, a86643, trivial⟩

theorem a86648 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2166.g86648 ⟨a86647, a86639, trivial⟩

theorem a86649 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2166.g86649 ⟨a86648, trivial⟩

theorem a86650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86650 ⟨trivial, a86649, trivial⟩

theorem a86651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2166.g86651 ⟨trivial, trivial, trivial⟩

theorem a86652 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2166.g86652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86653 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2166.g86653 ⟨a86652, a86651, trivial, trivial⟩

theorem a86654 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2166.g86654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86655 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2166.g86655 ⟨a86654, a86653, trivial⟩

theorem a86656 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2166.g86656 ⟨a86655, trivial⟩

theorem a86657 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2166.g86657 ⟨trivial, trivial, trivial, trivial⟩

theorem a86658 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86658 ⟨trivial, a86657, trivial⟩

theorem a86659 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2166.g86659 ⟨a86658, trivial⟩

theorem a86660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2166.g86660 ⟨a86659, a86656, trivial, trivial⟩

theorem a86661 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2166.g86661 ⟨a86660, a86650, trivial⟩

theorem a86662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2166.g86662 ⟨a86661, trivial⟩

theorem a86663 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2166.g86663 ⟨trivial, trivial, trivial, trivial⟩

theorem a86664 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2166.g86664 ⟨trivial, trivial, a86663, trivial⟩

theorem a86665 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86665 ⟨trivial, a86664, trivial⟩

theorem a86666 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2166.g86666 ⟨trivial, a86665, trivial, trivial, trivial⟩

theorem a86667 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2166.g86667 ⟨a86666, trivial⟩

theorem a86668 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86668 ⟨trivial, a86667, trivial⟩

theorem a86669 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2166.g86669 ⟨trivial, a86668, trivial, trivial, trivial⟩

theorem a86670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2166.g86670 ⟨a86669, trivial, trivial⟩

theorem a86671 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2166.g86671 ⟨a86670, a86662, trivial⟩

theorem a86672 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2166.g86672 ⟨trivial, trivial, trivial⟩

theorem a86673 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2166.g86673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86674 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2166.g86674 ⟨a86673, trivial⟩

theorem a86675 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2166.g86675 ⟨trivial, a86674, trivial⟩

theorem a86676 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2166.g86676 ⟨trivial, trivial, a86675, trivial, trivial, trivial, trivial⟩

theorem a86677 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2166.g86677 ⟨a86676, trivial, trivial, trivial, trivial, trivial⟩

theorem a86678 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2166.g86678 ⟨a86677, trivial, trivial, a86672, trivial⟩

theorem a86679 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2166.g86679 ⟨a86678, a86671, trivial⟩

theorem a86680 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2167.g86680 ⟨trivial, trivial, trivial, trivial⟩

theorem a86681 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2167.g86681 ⟨a86680, trivial, trivial⟩

theorem a86682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2167.g86682 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86683 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2167.g86683 ⟨a86682, a86681, trivial⟩

theorem a86684 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2167.g86684 ⟨trivial, trivial, trivial⟩

theorem a86685 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2167.g86685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2167.g86686 ⟨a86685, a86684, a86683, trivial⟩

theorem a86687 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2167.g86687 ⟨trivial, trivial, trivial⟩

theorem a86688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2167.g86688 ⟨trivial, a86687, trivial, trivial, trivial⟩

theorem a86689 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2167.g86689 ⟨a86688, trivial, trivial⟩

theorem a86690 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86690 ⟨trivial, a86689, trivial⟩

theorem a86691 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2167.g86691 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86692 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2167.g86692 ⟨a86691, a86690, trivial⟩

theorem a86693 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2167.g86693 ⟨a86692, trivial⟩

theorem a86694 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2167.g86694 ⟨trivial, trivial, trivial, trivial⟩

theorem a86695 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2167.g86695 ⟨trivial, trivial, trivial, a86694, trivial⟩

theorem a86696 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2167.g86696 ⟨trivial, trivial, trivial, trivial⟩

theorem a86697 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86697 ⟨trivial, a86696, trivial⟩

theorem a86698 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86698 ⟨trivial, a86697, trivial⟩

theorem a86699 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86699 ⟨trivial, a86698, trivial⟩

theorem a86700 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2167.g86700 ⟨trivial, trivial, trivial, trivial⟩

theorem a86701 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2167.g86701 ⟨a86700, trivial⟩

theorem a86702 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2167.g86702 ⟨trivial, trivial, trivial, trivial⟩

theorem a86703 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86703 ⟨trivial, a86702, trivial⟩

theorem a86704 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86704 ⟨trivial, a86703, trivial⟩

theorem a86705 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2167.g86705 ⟨trivial, trivial, a86704, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86706 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2167.g86706 ⟨a86705, a86701, a86699, trivial, trivial, trivial, a86695, trivial⟩

theorem a86707 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2167.g86707 ⟨a86706, a86693, trivial, trivial, a86686, trivial⟩

theorem a86708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2167.g86708 ⟨a86707, a86679, trivial⟩

theorem a86709 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2167.g86709 ⟨trivial, trivial, trivial⟩

theorem a86710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2167.g86710 ⟨a86709, trivial⟩

theorem a86711 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86711 ⟨trivial, a86710, trivial⟩

theorem a86712 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86712 ⟨trivial, a86711, trivial⟩

theorem a86713 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2167.g86713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86714 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2167.g86714 ⟨a86713, a86712, trivial⟩

theorem a86715 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86715 ⟨trivial, a86714, trivial⟩

theorem a86716 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2167.g86716 ⟨a86715, trivial⟩

theorem a86717 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2167.g86717 ⟨trivial, trivial, trivial⟩

theorem a86718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2167.g86718 ⟨trivial, a86717, trivial⟩

theorem a86719 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2167.g86719 ⟨a86718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
