module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0464
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0465
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0466
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0467
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0115

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a18560 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18560 ⟨trivial, a18559, trivial⟩

theorem a18561 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0464.g18561 ⟨trivial, a18560, trivial, trivial, trivial, trivial⟩

theorem a18562 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18562 ⟨trivial, a18561, trivial⟩

theorem a18563 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0464.g18563 ⟨trivial, a18562, trivial, trivial, trivial, trivial, trivial, a18558, trivial⟩

theorem a18564 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0464.g18564 ⟨a18563, a18556, trivial, trivial, trivial, a18543, trivial⟩

theorem a18565 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0464.g18565 ⟨a18564, a18532, a18487, trivial⟩

theorem a18566 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0464.g18566 ⟨a18565, trivial⟩

theorem a18567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0464.g18567 ⟨trivial, trivial, trivial, trivial⟩

theorem a18568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0464.g18568 ⟨trivial, trivial, trivial, trivial⟩

theorem a18569 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18569 ⟨trivial, a18568, trivial⟩

theorem a18570 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0464.g18570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18571 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0464.g18571 ⟨a18570, a18569, a18567, trivial⟩

theorem a18572 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0464.g18572 ⟨a18571, trivial⟩

theorem a18573 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0464.g18573 ⟨a18572, a18566, trivial⟩

theorem a18574 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0464.g18574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18575 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0464.g18575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18576 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0464.g18576 ⟨a18575, a18574, trivial⟩

theorem a18577 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18577 ⟨trivial, a18576, trivial⟩

theorem a18578 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0464.g18578 ⟨trivial, trivial, trivial, trivial⟩

theorem a18579 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18579 ⟨trivial, a18578, trivial⟩

theorem a18580 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0464.g18580 ⟨trivial, a18579, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18581 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0464.g18581 ⟨a18580, a18577, trivial, trivial, trivial, trivial⟩

theorem a18582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0464.g18582 ⟨a18581, trivial, trivial⟩

theorem a18583 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0464.g18583 ⟨trivial, trivial, trivial⟩

theorem a18584 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18584 ⟨trivial, a18583, trivial⟩

theorem a18585 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0464.g18585 ⟨trivial, a18584, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0464.g18586 ⟨a18585, trivial, trivial⟩

theorem a18587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0464.g18587 ⟨trivial, trivial, trivial, trivial⟩

theorem a18588 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0464.g18588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18589 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0464.g18589 ⟨a18588, a18587, trivial⟩

theorem a18590 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18590 ⟨trivial, a18589, trivial⟩

theorem a18591 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0464.g18591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18592 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0464.g18592 ⟨a18591, a18590, trivial, trivial⟩

theorem a18593 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18593 ⟨trivial, a18592, trivial⟩

theorem a18594 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0464.g18594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18595 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0464.g18595 ⟨trivial, a18594, trivial⟩

theorem a18596 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0464.g18596 ⟨trivial, a18595, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0464.g18597 ⟨a18596, a18593, trivial, trivial, a18586, trivial⟩

theorem a18598 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0464.g18598 ⟨a18597, a18582, trivial⟩

theorem a18599 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0464.g18599 ⟨trivial, trivial, trivial⟩

theorem a18600 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18600 ⟨trivial, a18599, trivial⟩

theorem a18601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0465.g18601 ⟨trivial, a18600, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0465.g18602 ⟨a18601, trivial, trivial⟩

theorem a18603 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0465.g18603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18604 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0465.g18604 ⟨a18603, trivial, trivial⟩

theorem a18605 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18605 ⟨trivial, a18604, trivial⟩

theorem a18606 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0465.g18606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18607 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0465.g18607 ⟨a18606, a18605, a18602, trivial⟩

theorem a18608 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0465.g18608 ⟨trivial, trivial, trivial, trivial⟩

theorem a18609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0465.g18609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18610 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0465.g18610 ⟨a18609, a18608, trivial⟩

theorem a18611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18611 ⟨trivial, a18610, trivial⟩

theorem a18612 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0465.g18612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18613 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0465.g18613 ⟨a18612, a18611, trivial, trivial⟩

theorem a18614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0465.g18614 ⟨trivial, trivial, trivial⟩

theorem a18615 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18615 ⟨trivial, a18614, trivial⟩

theorem a18616 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0465.g18616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18617 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0465.g18617 ⟨a18616, a18615, trivial, trivial⟩

theorem a18618 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18618 ⟨trivial, a18617, trivial⟩

theorem a18619 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0465.g18619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18620 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0465.g18620 ⟨a18619, a18618, a18613, trivial⟩

theorem a18621 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18621 ⟨trivial, a18620, trivial⟩

theorem a18622 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0465.g18622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18623 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0465.g18623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18624 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0465.g18624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18625 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18625 ⟨trivial, a18624, trivial⟩

theorem a18626 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0465.g18626 ⟨trivial, a18625, trivial, a18623, trivial⟩

theorem a18627 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18627 ⟨trivial, a18626, trivial⟩

theorem a18628 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0465.g18628 ⟨trivial, a18627, trivial, trivial, trivial, trivial, trivial, a18622, trivial⟩

theorem a18629 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0465.g18629 ⟨a18628, a18621, trivial, trivial, a18607, trivial⟩

theorem a18630 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0465.g18630 ⟨a18629, a18598, trivial⟩

theorem a18631 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0465.g18631 ⟨trivial, trivial, trivial⟩

theorem a18632 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0465.g18632 ⟨a18631, trivial⟩

theorem a18633 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0465.g18633 ⟨a18632, a18630, trivial⟩

theorem a18634 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0465.g18634 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18635 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18635 ⟨trivial, a18634, trivial⟩

theorem a18636 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0465.g18636 ⟨trivial, a18635, trivial⟩

theorem a18637 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0465.g18637 ⟨trivial, a18636, trivial, trivial, trivial, trivial⟩

theorem a18638 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0465.g18638 ⟨a18637, trivial, trivial⟩

theorem a18639 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0465.g18639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18640 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0466.g18640 ⟨a18639, a18638, trivial⟩

theorem a18641 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0466.g18641 ⟨trivial, trivial, trivial⟩

theorem a18642 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0466.g18642 ⟨trivial, trivial, trivial⟩

theorem a18643 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0466.g18643 ⟨trivial, trivial, trivial⟩

theorem a18644 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18644 ⟨trivial, a18643, trivial⟩

theorem a18645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0466.g18645 ⟨trivial, a18644, a18642, trivial, trivial, a18641, trivial⟩

theorem a18646 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0466.g18646 ⟨a18645, trivial, trivial⟩

theorem a18647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0466.g18647 ⟨trivial, trivial, trivial, trivial⟩

theorem a18648 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0466.g18648 ⟨trivial, trivial, trivial, trivial, a18647, trivial⟩

theorem a18649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0466.g18649 ⟨a18648, a18646, trivial⟩

theorem a18650 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18650 ⟨trivial, a18649, trivial⟩

theorem a18651 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0466.g18651 ⟨trivial, trivial, trivial, trivial⟩

theorem a18652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0466.g18652 ⟨trivial, trivial, trivial⟩

theorem a18653 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18653 ⟨trivial, a18652, trivial⟩

theorem a18654 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0466.g18654 ⟨trivial, a18653, trivial, trivial⟩

theorem a18655 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0466.g18655 ⟨trivial, trivial, a18654, trivial⟩

theorem a18656 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18656 ⟨trivial, a18655, trivial⟩

theorem a18657 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0466.g18657 ⟨trivial, a18656, trivial, trivial, trivial, a18651, trivial⟩

theorem a18658 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0466.g18658 ⟨a18657, a18650, a18640, trivial⟩

theorem a18659 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0466.g18659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18660 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0466.g18660 ⟨a18659, trivial, trivial, trivial⟩

theorem a18661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0466.g18661 ⟨trivial, trivial, trivial, trivial⟩

theorem a18662 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18662 ⟨trivial, a18661, trivial⟩

theorem a18663 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18663 ⟨trivial, a18662, trivial⟩

theorem a18664 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0466.g18664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18665 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0466.g18665 ⟨a18664, a18663, trivial, trivial⟩

theorem a18666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18666 ⟨trivial, a18665, trivial⟩

theorem a18667 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0466.g18667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18668 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18668 ⟨trivial, a18667, trivial⟩

theorem a18669 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0466.g18669 ⟨trivial, a18668, trivial, trivial, trivial, trivial, trivial⟩

theorem a18670 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0466.g18670 ⟨a18669, a18666, a18660, trivial⟩

theorem a18671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0466.g18671 ⟨trivial, trivial, trivial, trivial⟩

theorem a18672 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18672 ⟨trivial, a18671, trivial⟩

theorem a18673 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18673 ⟨trivial, a18672, trivial⟩

theorem a18674 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0466.g18674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18675 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0466.g18675 ⟨a18674, a18673, trivial, trivial⟩

theorem a18676 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0466.g18676 ⟨trivial, trivial, trivial, trivial⟩

theorem a18677 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18677 ⟨trivial, a18676, trivial⟩

theorem a18678 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0466.g18678 ⟨trivial, a18677, trivial⟩

theorem a18679 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0466.g18679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18680 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0467.g18680 ⟨a18679, a18678, trivial, trivial⟩

theorem a18681 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18681 ⟨trivial, a18680, trivial⟩

theorem a18682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0467.g18682 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18683 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0467.g18683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18684 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18684 ⟨trivial, a18683, trivial⟩

theorem a18685 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0467.g18685 ⟨trivial, a18684, trivial, trivial, trivial, a18682, trivial⟩

theorem a18686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0467.g18686 ⟨a18685, a18681, a18675, trivial⟩

theorem a18687 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18687 ⟨trivial, a18686, trivial⟩

theorem a18688 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0467.g18688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18689 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0467.g18689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18690 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0467.g18690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18691 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18691 ⟨trivial, a18690, trivial⟩

theorem a18692 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0467.g18692 ⟨trivial, a18691, trivial, a18689, trivial⟩

theorem a18693 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18693 ⟨trivial, a18692, trivial⟩

theorem a18694 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0467.g18694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18695 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0467.g18695 ⟨a18694, a18693, trivial, trivial, trivial, a18688, trivial⟩

theorem a18696 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0467.g18696 ⟨a18695, a18687, a18670, trivial⟩

theorem a18697 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0467.g18697 ⟨a18696, trivial⟩

theorem a18698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0467.g18698 ⟨trivial, trivial, trivial, trivial⟩

theorem a18699 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18699 ⟨trivial, a18698, trivial⟩

theorem a18700 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0467.g18700 ⟨trivial, a18699, trivial, trivial⟩

theorem a18701 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0467.g18701 ⟨trivial, trivial, trivial, trivial⟩

theorem a18702 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0467.g18702 ⟨trivial, a18701, trivial, trivial⟩

theorem a18703 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0467.g18703 ⟨trivial, trivial, trivial, trivial⟩

theorem a18704 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18704 ⟨trivial, a18703, trivial⟩

theorem a18705 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0467.g18705 ⟨trivial, a18704, a18702, trivial⟩

theorem a18706 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18706 ⟨trivial, a18705, trivial⟩

theorem a18707 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0467.g18707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18708 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0467.g18708 ⟨a18707, a18706, trivial, a18700, trivial⟩

theorem a18709 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0467.g18709 ⟨a18708, trivial⟩

theorem a18710 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0467.g18710 ⟨a18709, a18697, trivial, trivial, a18658, trivial⟩

theorem a18711 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0467.g18711 ⟨a18710, a18633, a18573, trivial, a18457, trivial⟩

theorem a18712 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0467.g18712 ⟨a18711, trivial, trivial⟩

theorem a18713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0467.g18713 ⟨a18712, trivial, trivial⟩

theorem a18714 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0467.g18714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18715 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0467.g18715 ⟨a18714, trivial, trivial⟩

theorem a18716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0467.g18716 ⟨a18715, trivial, trivial⟩

theorem a18717 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0467.g18717 ⟨trivial, a18716, trivial⟩

theorem a18718 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0467.g18718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0467.g18719 ⟨a18718, trivial, a18717, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
