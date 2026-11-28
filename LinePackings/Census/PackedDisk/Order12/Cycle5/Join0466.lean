module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1864
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1865
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1866
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1867
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0465

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a74560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1864.g74560 ⟨a74559, a74552, trivial, trivial, a74550, trivial⟩

theorem a74561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1864.g74561 ⟨a74560, a74546, trivial⟩

theorem a74562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1864.g74562 ⟨trivial, trivial, trivial⟩

theorem a74563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1864.g74563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1864.g74564 ⟨a74563, a74562, trivial⟩

theorem a74565 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74565 ⟨trivial, a74564, trivial⟩

theorem a74566 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74566 ⟨a74565, trivial⟩

theorem a74567 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1864.g74567 ⟨trivial, trivial, trivial⟩

theorem a74568 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1864.g74568 ⟨trivial, trivial, trivial⟩

theorem a74569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74569 ⟨a74568, trivial⟩

theorem a74570 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74570 ⟨a74569, trivial⟩

theorem a74571 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74571 ⟨trivial, a74570, trivial⟩

theorem a74572 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74572 ⟨trivial, a74571, trivial⟩

theorem a74573 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74573 ⟨trivial, a74572, trivial⟩

theorem a74574 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1864.g74574 ⟨trivial, a74573, a74567, trivial⟩

theorem a74575 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1864.g74575 ⟨a74574, a74566, trivial⟩

theorem a74576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1864.g74576 ⟨trivial, trivial, trivial⟩

theorem a74577 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74577 ⟨trivial, a74576, trivial⟩

theorem a74578 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1864.g74578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1864.g74579 ⟨a74578, a74577, trivial, trivial⟩

theorem a74580 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1864.g74580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74581 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1864.g74581 ⟨a74580, trivial, trivial, trivial, trivial⟩

theorem a74582 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1864.g74582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74583 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74583 ⟨trivial, a74582, trivial⟩

theorem a74584 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1864.g74584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1864.g74585 ⟨a74584, a74583, trivial, trivial, a74581, trivial⟩

theorem a74586 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1864.g74586 ⟨a74585, a74579, trivial⟩

theorem a74587 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74587 ⟨a74586, trivial⟩

theorem a74588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1864.g74588 ⟨trivial, a74587, trivial⟩

theorem a74589 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1864.g74589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74590 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1864.g74590 ⟨a74589, trivial, trivial, trivial⟩

theorem a74591 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1864.g74591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74592 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1864.g74592 ⟨a74591, a74590, trivial⟩

theorem a74593 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74593 ⟨a74592, trivial⟩

theorem a74594 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1864.g74594 ⟨trivial, trivial, trivial⟩

theorem a74595 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74595 ⟨a74594, trivial⟩

theorem a74596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1864.g74596 ⟨a74595, a74593, trivial, trivial⟩

theorem a74597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1864.g74597 ⟨a74596, a74588, trivial⟩

theorem a74598 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1864.g74598 ⟨a74597, trivial⟩

theorem a74599 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1864.g74599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74600 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1865.g74600 ⟨a74599, trivial, trivial, trivial⟩

theorem a74601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74601 ⟨trivial, a74600, trivial⟩

theorem a74602 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1865.g74602 ⟨trivial, a74601, trivial, trivial, trivial⟩

theorem a74603 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1865.g74603 ⟨a74602, trivial⟩

theorem a74604 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74604 ⟨trivial, a74603, trivial⟩

theorem a74605 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1865.g74605 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74606 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1865.g74606 ⟨a74605, a74604, trivial, trivial, trivial⟩

theorem a74607 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1865.g74607 ⟨a74606, trivial, trivial⟩

theorem a74608 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1865.g74608 ⟨a74607, a74598, trivial⟩

theorem a74609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1865.g74609 ⟨trivial, trivial, trivial⟩

theorem a74610 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1865.g74610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74611 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1865.g74611 ⟨a74610, trivial⟩

theorem a74612 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74612 ⟨trivial, a74611, trivial⟩

theorem a74613 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block1865.g74613 ⟨trivial, trivial, a74612, trivial, trivial, trivial, trivial⟩

theorem a74614 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1865.g74614 ⟨a74613, trivial, trivial, trivial, trivial, trivial⟩

theorem a74615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1865.g74615 ⟨a74614, trivial, trivial, a74609, trivial⟩

theorem a74616 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1865.g74616 ⟨a74615, a74608, trivial⟩

theorem a74617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1865.g74617 ⟨trivial, trivial, trivial, trivial⟩

theorem a74618 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1865.g74618 ⟨a74617, trivial, trivial⟩

theorem a74619 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1865.g74619 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74620 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1865.g74620 ⟨a74619, a74618, trivial⟩

theorem a74621 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1865.g74621 ⟨trivial, trivial, trivial⟩

theorem a74622 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1865.g74622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1865.g74623 ⟨a74622, a74621, a74620, trivial⟩

theorem a74624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1865.g74624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1865.g74625 ⟨a74624, trivial, trivial⟩

theorem a74626 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74626 ⟨trivial, a74625, trivial⟩

theorem a74627 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1865.g74627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74628 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1865.g74628 ⟨a74627, a74626, trivial⟩

theorem a74629 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1865.g74629 ⟨a74628, trivial⟩

theorem a74630 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1865.g74630 ⟨trivial, trivial, trivial, trivial⟩

theorem a74631 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1865.g74631 ⟨trivial, trivial, trivial, a74630, trivial⟩

theorem a74632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1865.g74632 ⟨trivial, trivial, trivial, trivial⟩

theorem a74633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74633 ⟨trivial, a74632, trivial⟩

theorem a74634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1865.g74634 ⟨trivial, a74633, trivial, trivial⟩

theorem a74635 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74635 ⟨trivial, a74634, trivial⟩

theorem a74636 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74636 ⟨trivial, a74635, trivial⟩

theorem a74637 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1865.g74637 ⟨trivial, a74636, trivial⟩

theorem a74638 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1865.g74638 ⟨trivial, trivial, trivial, trivial⟩

theorem a74639 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1865.g74639 ⟨a74638, trivial⟩

theorem a74640 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1866.g74640 ⟨trivial, trivial, trivial, trivial⟩

theorem a74641 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74641 ⟨trivial, a74640, trivial⟩

theorem a74642 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74642 ⟨trivial, a74641, trivial⟩

theorem a74643 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block1866.g74643 ⟨trivial, trivial, a74642, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74644 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1866.g74644 ⟨a74643, a74639, a74637, trivial, trivial, trivial, a74631, trivial⟩

theorem a74645 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1866.g74645 ⟨a74644, a74629, trivial, trivial, a74623, trivial⟩

theorem a74646 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1866.g74646 ⟨a74645, a74616, trivial⟩

theorem a74647 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74647 ⟨trivial, trivial, trivial⟩

theorem a74648 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1866.g74648 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74649 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1866.g74649 ⟨a74648, a74647, trivial⟩

theorem a74650 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74650 ⟨trivial, a74649, trivial⟩

theorem a74651 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1866.g74651 ⟨a74650, a74646, trivial⟩

theorem a74652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74652 ⟨trivial, trivial, trivial⟩

theorem a74653 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74653 ⟨trivial, a74652, trivial⟩

theorem a74654 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1866.g74654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74655 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1866.g74655 ⟨a74654, a74653, trivial⟩

theorem a74656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74656 ⟨trivial, trivial, trivial⟩

theorem a74657 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1866.g74657 ⟨a74656, trivial⟩

theorem a74658 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74658 ⟨trivial, a74657, trivial⟩

theorem a74659 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74659 ⟨trivial, a74658, trivial⟩

theorem a74660 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1866.g74660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74661 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1866.g74661 ⟨a74660, a74659, trivial⟩

theorem a74662 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74662 ⟨trivial, a74661, trivial⟩

theorem a74663 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1866.g74663 ⟨trivial, a74662, trivial, a74655, trivial⟩

theorem a74664 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1866.g74664 ⟨a74663, a74651, a74575, a74561, trivial⟩

theorem a74665 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74665 ⟨trivial, trivial, trivial⟩

theorem a74666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74666 ⟨trivial, a74665, trivial⟩

theorem a74667 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74667 ⟨trivial, trivial, trivial⟩

theorem a74668 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74668 ⟨trivial, trivial, trivial⟩

theorem a74669 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1866.g74669 ⟨trivial, a74668, trivial, trivial, a74667, trivial⟩

theorem a74670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1866.g74670 ⟨a74669, a74666, trivial, trivial⟩

theorem a74671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1866.g74671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1866.g74672 ⟨trivial, trivial, trivial, trivial, a74671, trivial⟩

theorem a74673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1866.g74673 ⟨a74672, a74670, trivial⟩

theorem a74674 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1866.g74674 ⟨a74673, trivial⟩

theorem a74675 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1866.g74675 ⟨trivial, trivial, trivial⟩

theorem a74676 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74676 ⟨trivial, a74675, trivial⟩

theorem a74677 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1866.g74677 ⟨trivial, a74676, trivial, trivial⟩

theorem a74678 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1866.g74678 ⟨trivial, a74677, trivial⟩

theorem a74679 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1866.g74679 ⟨a74678, trivial⟩

theorem a74680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1867.g74680 ⟨a74679, a74674, trivial⟩

theorem a74681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1867.g74681 ⟨trivial, trivial, trivial, trivial⟩

theorem a74682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1867.g74682 ⟨trivial, a74681, trivial⟩

theorem a74683 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1867.g74683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74684 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1867.g74684 ⟨a74683, a74682, trivial, trivial⟩

theorem a74685 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1867.g74685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74686 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1867.g74686 ⟨a74685, a74684, trivial⟩

theorem a74687 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1867.g74687 ⟨a74686, trivial⟩

theorem a74688 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1867.g74688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74689 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1867.g74689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a74688, trivial⟩

theorem a74690 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1867.g74690 ⟨trivial, trivial, trivial, a74689, trivial⟩

theorem a74691 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1867.g74691 ⟨trivial, a74690, trivial⟩

theorem a74692 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1867.g74692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74693 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1867.g74693 ⟨a74692, a74691, trivial, trivial, trivial, trivial⟩

theorem a74694 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1867.g74694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74695 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1867.g74695 ⟨a74694, trivial, a74693, trivial⟩

theorem a74696 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1867.g74696 ⟨a74695, trivial⟩

theorem a74697 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1867.g74697 ⟨a74696, a74687, trivial, trivial⟩

theorem a74698 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1867.g74698 ⟨a74697, a74680, trivial⟩

theorem a74699 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1867.g74699 ⟨a74698, trivial⟩

theorem a74700 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1867.g74700 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74701 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1867.g74701 ⟨a74700, trivial, trivial⟩

theorem a74702 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1867.g74702 ⟨trivial, trivial, trivial, trivial⟩

theorem a74703 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1867.g74703 ⟨trivial, trivial, a74702, trivial⟩

theorem a74704 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1867.g74704 ⟨trivial, a74703, trivial⟩

theorem a74705 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1867.g74705 ⟨trivial, a74704, trivial, trivial, trivial⟩

theorem a74706 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1867.g74706 ⟨a74705, trivial⟩

theorem a74707 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1867.g74707 ⟨trivial, trivial, trivial, trivial⟩

theorem a74708 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1867.g74708 ⟨trivial, a74707, trivial⟩

theorem a74709 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1867.g74709 ⟨trivial, a74708, trivial, trivial⟩

theorem a74710 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1867.g74710 ⟨a74709, trivial⟩

theorem a74711 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1867.g74711 ⟨trivial, a74710, a74706, trivial⟩

theorem a74712 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1867.g74712 ⟨trivial, trivial, trivial, trivial⟩

theorem a74713 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1867.g74713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74714 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1867.g74714 ⟨trivial, trivial, trivial, a74713, trivial⟩

theorem a74715 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1867.g74715 ⟨trivial, a74714, trivial⟩

theorem a74716 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1867.g74716 ⟨trivial, a74715, trivial, trivial⟩

theorem a74717 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1867.g74717 ⟨a74716, trivial⟩

theorem a74718 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1867.g74718 ⟨trivial, a74717, trivial, trivial, trivial, a74712, trivial⟩

theorem a74719 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1867.g74719 ⟨a74718, a74711, trivial, a74701, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
