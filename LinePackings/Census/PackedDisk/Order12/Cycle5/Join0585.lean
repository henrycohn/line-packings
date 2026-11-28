module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2340
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2341
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2342
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2343
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0584

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a93600 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2340.g93600 ⟨trivial, trivial, a93599, trivial⟩

theorem a93601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2340.g93601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93600, trivial⟩

theorem a93602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2340.g93602 ⟨a93601, a93597, trivial, trivial⟩

theorem a93603 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2340.g93603 ⟨trivial, trivial, trivial, trivial⟩

theorem a93604 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93604 ⟨trivial, a93603, trivial⟩

theorem a93605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2340.g93605 ⟨trivial, a93604, trivial, trivial, trivial⟩

theorem a93606 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2340.g93606 ⟨trivial, trivial, trivial, trivial, trivial, a93605, trivial⟩

theorem a93607 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2340.g93607 ⟨a93606, a93602, trivial⟩

theorem a93608 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93608 ⟨trivial, a93607, trivial⟩

theorem a93609 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2340.g93609 ⟨trivial, trivial, trivial, trivial⟩

theorem a93610 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2340.g93610 ⟨trivial, trivial, a93609, trivial⟩

theorem a93611 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2340.g93611 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93612 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2340.g93612 ⟨trivial, trivial, trivial, trivial⟩

theorem a93613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2340.g93613 ⟨trivial, trivial, trivial, trivial⟩

theorem a93614 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93614 ⟨trivial, a93613, trivial⟩

theorem a93615 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2340.g93615 ⟨trivial, a93614, trivial, trivial, trivial⟩

theorem a93616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2340.g93616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93617 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93617 ⟨trivial, a93616, trivial⟩

theorem a93618 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2340.g93618 ⟨trivial, a93617, a93615, trivial⟩

theorem a93619 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93619 ⟨trivial, a93618, trivial⟩

theorem a93620 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2340.g93620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93621 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2340.g93621 ⟨a93620, a93619, a93612, a93611, trivial, trivial, trivial, a93610, trivial⟩

theorem a93622 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2340.g93622 ⟨a93621, a93608, trivial, trivial⟩

theorem a93623 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93623 ⟨trivial, a93622, trivial⟩

theorem a93624 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2340.g93624 ⟨trivial, trivial, trivial, trivial⟩

theorem a93625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93625 ⟨trivial, a93624, trivial⟩

theorem a93626 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93626 ⟨trivial, a93625, trivial⟩

theorem a93627 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2340.g93627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93628 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2340.g93628 ⟨a93627, a93626, trivial, trivial⟩

theorem a93629 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2340.g93629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93630 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2340.g93630 ⟨trivial, trivial, a93629, trivial⟩

theorem a93631 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2340.g93631 ⟨trivial, a93630, trivial⟩

theorem a93632 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2340.g93632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93633 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2340.g93633 ⟨a93632, a93631, trivial, trivial, trivial⟩

theorem a93634 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2340.g93634 ⟨a93633, trivial⟩

theorem a93635 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2340.g93635 ⟨trivial, a93634, trivial, trivial, trivial, a93628, trivial⟩

theorem a93636 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block2340.g93636 ⟨a93635, a93623, a93596, a93587, trivial, a93574, trivial⟩

theorem a93637 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2340.g93637 ⟨a93636, a93562, a93451, trivial, trivial⟩

theorem a93638 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2340.g93638 ⟨a93637, trivial, trivial⟩

theorem a93639 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2340.g93639 ⟨trivial, trivial, trivial, trivial⟩

theorem a93640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2341.g93640 ⟨trivial, trivial, a93639, trivial⟩

theorem a93641 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2341.g93641 ⟨trivial, trivial, trivial⟩

theorem a93642 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2341.g93642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93643 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2341.g93643 ⟨a93642, trivial, a93641, trivial, trivial, trivial, a93640, trivial⟩

theorem a93644 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2341.g93644 ⟨a93643, trivial, trivial, trivial⟩

theorem a93645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2341.g93645 ⟨trivial, trivial, trivial, trivial⟩

theorem a93646 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93646 ⟨trivial, a93645, trivial⟩

theorem a93647 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93647 ⟨trivial, a93646, trivial⟩

theorem a93648 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2341.g93648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2341.g93649 ⟨a93648, a93647, trivial, trivial⟩

theorem a93650 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93650 ⟨trivial, a93649, trivial⟩

theorem a93651 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2341.g93651 ⟨trivial, a93650, trivial, trivial⟩

theorem a93652 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2341.g93652 ⟨trivial, trivial, a93651, trivial⟩

theorem a93653 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 4, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2341.g93653 ⟨trivial, trivial, trivial⟩

theorem a93654 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 4, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93654 ⟨trivial, a93653, trivial⟩

theorem a93655 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2341.g93655 ⟨trivial, a93654, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93656 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2341.g93656 ⟨a93655, trivial, trivial⟩

theorem a93657 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93657 ⟨trivial, a93656, trivial⟩

theorem a93658 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2341.g93658 ⟨trivial, a93657, trivial, trivial⟩

theorem a93659 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2341.g93659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93660 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2341.g93660 ⟨a93659, trivial, trivial, trivial⟩

theorem a93661 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2341.g93661 ⟨trivial, trivial, a93660, trivial⟩

theorem a93662 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2341.g93662 ⟨trivial, trivial, trivial, trivial⟩

theorem a93663 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2341.g93663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93664 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2341.g93664 ⟨trivial, trivial, a93663, trivial⟩

theorem a93665 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93665 ⟨trivial, a93664, trivial⟩

theorem a93666 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2341.g93666 ⟨trivial, a93665, trivial, trivial, trivial⟩

theorem a93667 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93667 ⟨trivial, a93666, trivial⟩

theorem a93668 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93668 ⟨trivial, a93667, trivial⟩

theorem a93669 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2341.g93669 ⟨trivial, trivial, trivial⟩

theorem a93670 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2341.g93670 ⟨a93669, trivial⟩

theorem a93671 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block2341.g93671 ⟨a93670, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93672 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2341.g93672 ⟨a93671, a93668, a93662, trivial, trivial, trivial, a93661, trivial⟩

theorem a93673 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2341.g93673 ⟨a93672, trivial, trivial⟩

theorem a93674 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93674 ⟨trivial, a93673, trivial⟩

theorem a93675 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2341.g93675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2341.g93676 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93677 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2341.g93677 ⟨trivial, a93676, trivial⟩

theorem a93678 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2341.g93678 ⟨trivial, a93677, trivial, trivial⟩

theorem a93679 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2341.g93679 ⟨trivial, trivial, a93678, trivial⟩

theorem a93680 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2342.g93680 ⟨trivial, trivial, trivial, trivial⟩

theorem a93681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93681 ⟨trivial, a93680, trivial⟩

theorem a93682 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93682 ⟨trivial, a93681, trivial⟩

theorem a93683 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2342.g93683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93684 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2342.g93684 ⟨a93683, a93682, trivial, trivial⟩

theorem a93685 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93685 ⟨trivial, a93684, trivial⟩

theorem a93686 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 734 Block2342.g93686 ⟨trivial, a93685, trivial, trivial, a93679, trivial, trivial, trivial, trivial, a93675, trivial⟩

theorem a93687 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2342.g93687 ⟨a93686, a93674, a93658, a93652, trivial, trivial, a93644, trivial⟩

theorem a93688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2342.g93688 ⟨a93687, trivial, trivial⟩

theorem a93689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2342.g93689 ⟨trivial, trivial, trivial, trivial⟩

theorem a93690 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93690 ⟨trivial, a93689, trivial⟩

theorem a93691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93692 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2342.g93692 ⟨trivial, trivial, trivial, a93691, trivial⟩

theorem a93693 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93693 ⟨trivial, a93692, trivial⟩

theorem a93694 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93695 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93695 ⟨trivial, a93694, trivial⟩

theorem a93696 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93696 ⟨trivial, a93695, trivial⟩

theorem a93697 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2342.g93697 ⟨trivial, a93696, trivial, trivial, trivial, a93693, trivial⟩

theorem a93698 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2342.g93698 ⟨a93697, a93690, trivial, trivial⟩

theorem a93699 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93700 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93700 ⟨trivial, a93699, trivial⟩

theorem a93701 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93701 ⟨trivial, a93700, trivial⟩

theorem a93702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2342.g93702 ⟨trivial, a93701, trivial, trivial, trivial⟩

theorem a93703 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93704 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93704 ⟨trivial, a93703, trivial⟩

theorem a93705 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2342.g93705 ⟨trivial, a93704, trivial, trivial, trivial, trivial, a93702, trivial⟩

theorem a93706 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2342.g93706 ⟨a93705, trivial, a93698, trivial⟩

theorem a93707 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93707 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93708 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2342.g93708 ⟨a93707, trivial, trivial⟩

theorem a93709 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93709 ⟨trivial, a93708, trivial⟩

theorem a93710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93710 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93711 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2342.g93711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93712 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2342.g93712 ⟨a93711, a93710, trivial⟩

theorem a93713 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93713 ⟨trivial, a93712, trivial⟩

theorem a93714 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2342.g93714 ⟨trivial, a93713, trivial⟩

theorem a93715 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93716 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2342.g93716 ⟨a93715, a93714, trivial⟩

theorem a93717 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2342.g93717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93718 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2342.g93718 ⟨a93717, trivial, trivial, trivial⟩

theorem a93719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2342.g93719 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93720 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2343.g93720 ⟨trivial, trivial, trivial, trivial, trivial, a93719, trivial⟩

theorem a93721 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2343.g93721 ⟨a93720, a93718, trivial⟩

theorem a93722 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93722 ⟨trivial, a93721, trivial⟩

theorem a93723 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2343.g93723 ⟨trivial, trivial, trivial, trivial⟩

theorem a93724 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2343.g93724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93725 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93725 ⟨trivial, a93724, trivial⟩

theorem a93726 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93726 ⟨trivial, a93725, trivial⟩

theorem a93727 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2343.g93727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93728 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2343.g93728 ⟨a93727, a93726, a93723, trivial, trivial⟩

theorem a93729 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2343.g93729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93730 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93730 ⟨trivial, a93729, trivial⟩

theorem a93731 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2343.g93731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93732 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2343.g93732 ⟨a93731, a93730, trivial, a93728, trivial⟩

theorem a93733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2343.g93733 ⟨trivial, trivial, trivial, trivial⟩

theorem a93734 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93734 ⟨trivial, a93733, trivial⟩

theorem a93735 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93735 ⟨trivial, a93734, trivial⟩

theorem a93736 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93736 ⟨trivial, a93735, trivial⟩

theorem a93737 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2343.g93737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93738 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2343.g93738 ⟨trivial, trivial, a93737, trivial⟩

theorem a93739 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93739 ⟨trivial, a93738, trivial⟩

theorem a93740 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2343.g93740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93741 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2343.g93741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a93740, trivial⟩

theorem a93742 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2343.g93742 ⟨a93741, a93739, trivial, a93736, trivial, trivial, trivial, trivial, a93732, trivial⟩

theorem a93743 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2343.g93743 ⟨a93742, a93722, a93716, a93709, trivial, trivial, a93706, trivial⟩

theorem a93744 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2343.g93744 ⟨a93743, trivial, trivial⟩

theorem a93745 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2343.g93745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93746 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2343.g93746 ⟨a93745, trivial, trivial⟩

theorem a93747 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93747 ⟨trivial, a93746, trivial⟩

theorem a93748 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2343.g93748 ⟨a93747, a93744, trivial⟩

theorem a93749 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2343.g93749 ⟨trivial, trivial, trivial, trivial⟩

theorem a93750 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2343.g93750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93751 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block2343.g93751 ⟨a93750, trivial, trivial, trivial, trivial, trivial, trivial, a93749, trivial⟩

theorem a93752 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2343.g93752 ⟨a93751, trivial, trivial, trivial⟩

theorem a93753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2343.g93753 ⟨trivial, trivial, trivial⟩

theorem a93754 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2343.g93754 ⟨trivial, trivial, trivial, trivial, trivial, a93753, trivial⟩

theorem a93755 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2343.g93755 ⟨a93754, trivial, trivial, trivial⟩

theorem a93756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2343.g93756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93757 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2343.g93757 ⟨trivial, trivial, trivial, trivial, trivial, a93756, trivial⟩

theorem a93758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2343.g93758 ⟨a93757, a93755, trivial⟩

theorem a93759 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2343.g93759 ⟨trivial, a93758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
