module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0464
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0465
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0466
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0467
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0111
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0113
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0114
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0115

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a18560 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0464.g18560 ⟨trivial, trivial, trivial, trivial⟩

theorem a18561 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18561 ⟨trivial, a18560, trivial⟩

theorem a18562 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0464.g18562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18563 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0464.g18563 ⟨a18562, a18561, a18559, trivial, trivial, trivial, a18556, trivial⟩

theorem a18564 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0464.g18564 ⟨a18563, a18555, a18551, trivial⟩

theorem a18565 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18565 ⟨trivial, a18564, trivial⟩

theorem a18566 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0464.g18566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18567 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0464.g18567 ⟨trivial, trivial, trivial, trivial⟩

theorem a18568 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18568 ⟨trivial, a18567, trivial⟩

theorem a18569 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0464.g18569 ⟨trivial, a18568, trivial, trivial, trivial⟩

theorem a18570 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18570 ⟨trivial, a18569, trivial⟩

theorem a18571 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0464.g18571 ⟨trivial, a18570, trivial, trivial, trivial, trivial, a18566, trivial⟩

theorem a18572 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0464.g18572 ⟨a18571, a18565, a18549, a18547, trivial⟩

theorem a18573 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0464.g18573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18574 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18574 ⟨trivial, a18573, trivial⟩

theorem a18575 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0464.g18575 ⟨a18574, a18572, trivial⟩

theorem a18576 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0464.g18576 ⟨trivial, trivial, trivial, trivial⟩

theorem a18577 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18577 ⟨trivial, a18576, trivial⟩

theorem a18578 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18578 ⟨trivial, a18577, trivial⟩

theorem a18579 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0464.g18579 ⟨trivial, a18578, trivial, trivial, trivial⟩

theorem a18580 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0464.g18580 ⟨trivial, trivial, trivial, trivial⟩

theorem a18581 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0464.g18581 ⟨trivial, trivial, trivial⟩

theorem a18582 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18582 ⟨trivial, a18581, trivial⟩

theorem a18583 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0464.g18583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18584 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0464.g18584 ⟨a18583, a18582, a18580, trivial, trivial⟩

theorem a18585 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18585 ⟨trivial, a18584, trivial⟩

theorem a18586 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0464.g18586 ⟨trivial, a18585, trivial, trivial, a18579, trivial⟩

theorem a18587 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0464.g18587 ⟨trivial, trivial, trivial, trivial⟩

theorem a18588 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0464.g18588 ⟨trivial, trivial, a18587, trivial⟩

theorem a18589 : GoodAt (mkPar 10 4) tab10 [3, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0464.g18589 ⟨trivial, trivial, a18588, trivial⟩

theorem a18590 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0464.g18590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18591 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0464.g18591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18592 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18592 ⟨trivial, a18591, trivial⟩

theorem a18593 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0464.g18593 ⟨trivial, a18592, trivial, a18590, trivial⟩

theorem a18594 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0464.g18594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18595 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18595 ⟨trivial, a18594, trivial⟩

theorem a18596 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0464.g18596 ⟨trivial, a18595, trivial, trivial, trivial, trivial⟩

theorem a18597 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0464.g18597 ⟨trivial, trivial, trivial, trivial⟩

theorem a18598 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0464.g18598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18599 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0464.g18599 ⟨trivial, a18598, trivial⟩

theorem a18600 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block0465.g18600 ⟨trivial, a18599, a18597, trivial, trivial, trivial⟩

theorem a18601 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18601 ⟨trivial, a18600, trivial⟩

theorem a18602 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0465.g18602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18603 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0465.g18603 ⟨a18602, a18601, trivial, a18596, trivial⟩

theorem a18604 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18604 ⟨trivial, a18603, trivial⟩

theorem a18605 : GoodAt (mkPar 10 4) tab10 [4, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0465.g18605 ⟨trivial, a18604, a18593, trivial⟩

theorem a18606 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0465.g18606 ⟨trivial, trivial, trivial, trivial⟩

theorem a18607 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18607 ⟨trivial, a18606, trivial⟩

theorem a18608 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0465.g18608 ⟨trivial, a18607, trivial, trivial, trivial⟩

theorem a18609 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0465.g18609 ⟨trivial, trivial, trivial, trivial⟩

theorem a18610 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0465.g18610 ⟨trivial, trivial, trivial, trivial⟩

theorem a18611 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18611 ⟨trivial, a18610, trivial⟩

theorem a18612 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0465.g18612 ⟨trivial, a18611, trivial, trivial⟩

theorem a18613 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0465.g18613 ⟨trivial, trivial, trivial, trivial⟩

theorem a18614 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18614 ⟨trivial, a18613, trivial⟩

theorem a18615 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block0465.g18615 ⟨trivial, a18614, a18612, a18609, trivial⟩

theorem a18616 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18616 ⟨trivial, a18615, trivial⟩

theorem a18617 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0465.g18617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18618 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0465.g18618 ⟨a18617, a18616, trivial, trivial, a18608, trivial⟩

theorem a18619 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18619 ⟨trivial, a18618, trivial⟩

theorem a18620 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0465.g18620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18621 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0465.g18621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18622 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0465.g18622 ⟨a18621, trivial⟩

theorem a18623 : GoodAt (mkPar 10 4) tab10 [4, 6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0465.g18623 ⟨a18622, trivial, trivial⟩

theorem a18624 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0465.g18624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18625 : GoodAt (mkPar 10 4) tab10 [5, 6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0465.g18625 ⟨a18624, trivial⟩

theorem a18626 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0465.g18626 ⟨a18625, a18623, trivial, trivial, trivial, a18620, trivial⟩

theorem a18627 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0465.g18627 ⟨a18626, a18619, a18605, a18589, trivial, trivial, a18586, trivial⟩

theorem a18628 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0465.g18628 ⟨a18627, a18575, a18533, a18482, trivial, trivial, a18475, trivial⟩

theorem a18629 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0465.g18629 ⟨a18628, a18425, a18307, trivial, trivial, a18227, trivial⟩

theorem a18630 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0465.g18630 ⟨a18629, a18083, a17888, trivial⟩

theorem a18631 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0465.g18631 ⟨trivial, trivial, trivial, trivial⟩

theorem a18632 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0465.g18632 ⟨trivial, a18631, trivial⟩

theorem a18633 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0465.g18633 ⟨trivial, a18632, trivial, trivial⟩

theorem a18634 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0465.g18634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18635 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0465.g18635 ⟨a18634, a18633, trivial⟩

theorem a18636 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0465.g18636 ⟨a18635, trivial⟩

theorem a18637 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0465.g18637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18638 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0465.g18638 ⟨a18637, trivial, trivial⟩

theorem a18639 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0465.g18639 ⟨trivial, trivial, trivial⟩

theorem a18640 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0466.g18640 ⟨a18639, trivial⟩

theorem a18641 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0466.g18641 ⟨trivial, trivial, trivial, trivial⟩

theorem a18642 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 27 Block0466.g18642 ⟨trivial, trivial, a18641, trivial, trivial, trivial⟩

theorem a18643 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0466.g18643 ⟨a18642, a18640, trivial, a18638, trivial⟩

theorem a18644 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0466.g18644 ⟨a18643, a18636, trivial⟩

theorem a18645 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0466.g18645 ⟨trivial, trivial, trivial⟩

theorem a18646 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0466.g18646 ⟨a18645, trivial⟩

theorem a18647 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0466.g18647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18648 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0466.g18648 ⟨a18647, a18646, trivial⟩

theorem a18649 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0466.g18649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18650 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0466.g18650 ⟨a18649, trivial, trivial, trivial, trivial⟩

theorem a18651 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0466.g18651 ⟨a18650, a18648, trivial⟩

theorem a18652 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0466.g18652 ⟨a18651, trivial⟩

theorem a18653 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0466.g18653 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18654 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0466.g18654 ⟨a18653, trivial, trivial⟩

theorem a18655 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0466.g18655 ⟨trivial, trivial, trivial⟩

theorem a18656 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0466.g18656 ⟨trivial, a18655, trivial⟩

theorem a18657 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0466.g18657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18658 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0466.g18658 ⟨a18657, a18656, a18654, trivial⟩

theorem a18659 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0466.g18659 ⟨trivial, trivial, trivial⟩

theorem a18660 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0466.g18660 ⟨trivial, a18659, trivial⟩

theorem a18661 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0466.g18661 ⟨trivial, a18660, trivial, trivial⟩

theorem a18662 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0466.g18662 ⟨trivial, trivial, trivial⟩

theorem a18663 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0466.g18663 ⟨trivial, trivial, trivial⟩

theorem a18664 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0466.g18664 ⟨trivial, a18663, trivial⟩

theorem a18665 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0466.g18665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18666 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0466.g18666 ⟨a18665, a18664, a18662, trivial⟩

theorem a18667 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0466.g18667 ⟨a18666, trivial⟩

theorem a18668 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0466.g18668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18669 : GoodAt (mkPar 10 4) tab10 [1, 4, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0466.g18669 ⟨trivial, trivial, trivial⟩

theorem a18670 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0466.g18670 ⟨trivial, a18669, trivial, trivial⟩

theorem a18671 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block0466.g18671 ⟨trivial, trivial, a18670, trivial, trivial, trivial, a18668, trivial⟩

theorem a18672 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0466.g18672 ⟨a18671, a18667, a18661, trivial, trivial, a18658, trivial⟩

theorem a18673 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0466.g18673 ⟨a18672, a18652, a18644, trivial⟩

theorem a18674 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0466.g18674 ⟨trivial, trivial, trivial, trivial⟩

theorem a18675 : GoodAt (mkPar 10 4) tab10 [1, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0466.g18675 ⟨trivial, a18674, trivial⟩

theorem a18676 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0466.g18676 ⟨a18675, a18673, trivial⟩

theorem a18677 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0466.g18677 ⟨a18676, a18630, trivial⟩

theorem a18678 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0466.g18678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18679 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0466.g18679 ⟨a18678, trivial⟩

theorem a18680 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0467.g18680 ⟨trivial, a18679, trivial, trivial⟩

theorem a18681 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0467.g18681 ⟨trivial, trivial, trivial⟩

theorem a18682 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0467.g18682 ⟨trivial, a18681, a18680, trivial, trivial⟩

theorem a18683 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0467.g18683 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18684 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0467.g18684 ⟨trivial, a18683, trivial⟩

theorem a18685 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0467.g18685 ⟨trivial, a18684, trivial, trivial, trivial, trivial⟩

theorem a18686 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0467.g18686 ⟨trivial, trivial, a18685, trivial⟩

theorem a18687 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0467.g18687 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18688 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0467.g18688 ⟨trivial, trivial, trivial, trivial⟩

theorem a18689 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0467.g18689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18690 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0467.g18690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18691 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0467.g18691 ⟨trivial, a18690, trivial⟩

theorem a18692 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0467.g18692 ⟨trivial, a18691, trivial, a18689, trivial⟩

theorem a18693 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0467.g18693 ⟨trivial, a18692, trivial⟩

theorem a18694 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0467.g18694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18695 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block0467.g18695 ⟨a18694, a18693, a18688, a18687, a18686, trivial⟩

theorem a18696 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0467.g18696 ⟨a18695, a18682, trivial⟩

theorem a18697 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0467.g18697 ⟨a18696, trivial⟩

theorem a18698 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0467.g18698 ⟨trivial, trivial, trivial, trivial⟩

theorem a18699 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0467.g18699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18700 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0467.g18700 ⟨trivial, trivial, trivial, a18699, trivial⟩

theorem a18701 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0467.g18701 ⟨trivial, a18700, trivial⟩

theorem a18702 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0467.g18702 ⟨trivial, a18701, trivial, trivial, trivial, trivial⟩

theorem a18703 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0467.g18703 ⟨a18702, trivial, a18698, trivial⟩

theorem a18704 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0467.g18704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18705 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0467.g18705 ⟨a18704, trivial, a18703, trivial⟩

theorem a18706 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0467.g18706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18707 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0467.g18707 ⟨trivial, trivial, a18706, trivial⟩

theorem a18708 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0467.g18708 ⟨trivial, a18707, trivial⟩

theorem a18709 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0467.g18709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18710 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0467.g18710 ⟨a18709, a18708, trivial, trivial, trivial, trivial, trivial⟩

theorem a18711 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0467.g18711 ⟨a18710, a18705, trivial⟩

theorem a18712 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0467.g18712 ⟨trivial, trivial, trivial⟩

theorem a18713 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0467.g18713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18714 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0467.g18714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18715 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0467.g18715 ⟨a18714, a18713, trivial⟩

theorem a18716 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0467.g18716 ⟨trivial, a18715, trivial⟩

theorem a18717 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0467.g18717 ⟨trivial, a18716, trivial, a18712, trivial⟩

theorem a18718 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0467.g18718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18719 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0467.g18719 ⟨a18718, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
