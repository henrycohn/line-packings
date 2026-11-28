module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0888
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0889
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0890
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0891
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0220
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0221

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a35520 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0888.g35520 ⟨a35519, a35514, a35495, trivial, trivial⟩

theorem a35521 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0888.g35521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0888.g35522 ⟨a35521, trivial, trivial, trivial⟩

theorem a35523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0888.g35523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35524 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0888.g35524 ⟨a35523, a35522, trivial⟩

theorem a35525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35525 ⟨trivial, a35524, trivial⟩

theorem a35526 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35526 ⟨trivial, a35525, trivial⟩

theorem a35527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0888.g35527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35528 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35528 ⟨trivial, a35527, trivial⟩

theorem a35529 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0888.g35529 ⟨trivial, trivial, trivial, trivial⟩

theorem a35530 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0888.g35530 ⟨trivial, a35529, trivial, trivial, trivial, a35528, trivial⟩

theorem a35531 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0888.g35531 ⟨a35530, trivial, trivial, trivial⟩

theorem a35532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0888.g35532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35533 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0888.g35533 ⟨trivial, trivial, trivial, trivial⟩

theorem a35534 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block0888.g35534 ⟨trivial, trivial, a35533, trivial, trivial, trivial, a35532, trivial⟩

theorem a35535 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0888.g35535 ⟨a35534, a35531, trivial⟩

theorem a35536 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35536 ⟨trivial, a35535, trivial⟩

theorem a35537 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0888.g35537 ⟨trivial, trivial, trivial, trivial⟩

theorem a35538 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35538 ⟨trivial, a35537, trivial⟩

theorem a35539 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35539 ⟨trivial, a35538, trivial⟩

theorem a35540 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block0888.g35540 ⟨trivial, trivial, a35539, trivial, trivial, trivial, trivial⟩

theorem a35541 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0888.g35541 ⟨a35540, a35536, a35526, trivial, trivial⟩

theorem a35542 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35542 ⟨trivial, a35541, trivial⟩

theorem a35543 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0888.g35543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35544 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0888.g35544 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35545 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35545 ⟨trivial, a35544, trivial⟩

theorem a35546 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0888.g35546 ⟨trivial, a35545, trivial, trivial, trivial, a35543, trivial⟩

theorem a35547 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0888.g35547 ⟨a35546, a35542, a35520, trivial⟩

theorem a35548 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0888.g35548 ⟨trivial, trivial, trivial, trivial⟩

theorem a35549 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0888.g35549 ⟨a35548, trivial⟩

theorem a35550 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0888.g35550 ⟨a35549, a35547, trivial⟩

theorem a35551 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0888.g35551 ⟨trivial, trivial, trivial⟩

theorem a35552 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35552 ⟨trivial, a35551, trivial⟩

theorem a35553 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0888.g35553 ⟨trivial, a35552, trivial, trivial, trivial⟩

theorem a35554 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0888.g35554 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35555 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0888.g35555 ⟨trivial, a35554, trivial⟩

theorem a35556 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0888.g35556 ⟨trivial, a35555, trivial, trivial, a35553, trivial⟩

theorem a35557 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0888.g35557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35558 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0888.g35558 ⟨a35557, trivial, trivial, trivial, trivial⟩

theorem a35559 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0888.g35559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35560 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0889.g35560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35561 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35561 ⟨trivial, a35560, trivial⟩

theorem a35562 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0889.g35562 ⟨trivial, a35561, a35559, trivial⟩

theorem a35563 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0889.g35563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35564 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0889.g35564 ⟨a35563, a35562, a35558, trivial⟩

theorem a35565 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35565 ⟨trivial, a35564, trivial⟩

theorem a35566 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0889.g35566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35567 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0889.g35567 ⟨a35566, a35565, trivial, trivial, trivial, trivial⟩

theorem a35568 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0889.g35568 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0889.g35569 ⟨trivial, trivial, a35568, trivial⟩

theorem a35570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35570 ⟨trivial, a35569, trivial⟩

theorem a35571 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35571 ⟨trivial, a35570, trivial⟩

theorem a35572 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0889.g35572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35573 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0889.g35573 ⟨trivial, trivial, a35572, trivial⟩

theorem a35574 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35574 ⟨trivial, a35573, trivial⟩

theorem a35575 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block0889.g35575 ⟨trivial, a35574, a35571, trivial, trivial, trivial⟩

theorem a35576 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35576 ⟨trivial, a35575, trivial⟩

theorem a35577 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0889.g35577 ⟨trivial, a35576, trivial, a35567, trivial⟩

theorem a35578 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0889.g35578 ⟨a35577, trivial⟩

theorem a35579 : GoodAt (mkPar 12 5) tab12 [6, 4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0889.g35579 ⟨trivial, a35578, trivial, trivial, trivial, trivial, a35556, trivial⟩

theorem a35580 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0889.g35580 ⟨a35579, a35550, trivial, a35494, trivial, trivial, a35464, trivial⟩

theorem a35581 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0889.g35581 ⟨a35580, a35448, trivial, trivial, a35374, trivial⟩

theorem a35582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0889.g35582 ⟨a35581, trivial, trivial, a35348, trivial⟩

theorem a35583 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0889.g35583 ⟨a35582, a35289, trivial⟩

theorem a35584 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0889.g35584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35585 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35585 ⟨trivial, a35584, trivial⟩

theorem a35586 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35586 ⟨trivial, a35585, trivial⟩

theorem a35587 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0889.g35587 ⟨trivial, a35586, trivial, trivial, trivial, trivial, trivial⟩

theorem a35588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0889.g35588 ⟨a35587, trivial, trivial, trivial⟩

theorem a35589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0889.g35589 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35590 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0889.g35590 ⟨a35589, a35588, trivial⟩

theorem a35591 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0889.g35591 ⟨trivial, trivial, a35590, trivial⟩

theorem a35592 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0889.g35592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35593 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0889.g35593 ⟨a35592, a35591, trivial⟩

theorem a35594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0889.g35594 ⟨trivial, trivial, trivial, trivial⟩

theorem a35595 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0889.g35595 ⟨trivial, a35594, trivial⟩

theorem a35596 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0889.g35596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0889.g35597 ⟨a35596, a35595, trivial, trivial, trivial⟩

theorem a35598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0889.g35598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35599 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0889.g35599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35600 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35600 ⟨trivial, a35599, trivial⟩

theorem a35601 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0890.g35601 ⟨trivial, a35600, trivial, trivial, trivial, a35598, trivial⟩

theorem a35602 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0890.g35602 ⟨a35601, a35597, trivial⟩

theorem a35603 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0890.g35603 ⟨a35602, trivial⟩

theorem a35604 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0890.g35604 ⟨trivial, a35603, trivial, trivial⟩

theorem a35605 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0890.g35605 ⟨trivial, trivial, trivial⟩

theorem a35606 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35606 ⟨trivial, a35605, trivial⟩

theorem a35607 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0890.g35607 ⟨trivial, a35606, trivial, trivial, trivial, trivial, trivial⟩

theorem a35608 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0890.g35608 ⟨a35607, trivial, trivial, trivial, trivial⟩

theorem a35609 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0890.g35609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35610 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35610 ⟨trivial, a35609, trivial⟩

theorem a35611 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0890.g35611 ⟨trivial, a35610, trivial, trivial, trivial, trivial, trivial⟩

theorem a35612 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0890.g35612 ⟨a35611, a35608, trivial⟩

theorem a35613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0890.g35613 ⟨trivial, trivial, trivial⟩

theorem a35614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0890.g35614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35615 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35615 ⟨trivial, a35614, trivial⟩

theorem a35616 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0890.g35616 ⟨trivial, a35615, trivial, trivial⟩

theorem a35617 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35617 ⟨trivial, a35616, trivial⟩

theorem a35618 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0890.g35618 ⟨trivial, a35617, trivial, trivial, trivial, a35613, trivial⟩

theorem a35619 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0890.g35619 ⟨a35618, trivial, a35612, trivial⟩

theorem a35620 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0890.g35620 ⟨trivial, trivial, trivial⟩

theorem a35621 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35621 ⟨trivial, a35620, trivial⟩

theorem a35622 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0890.g35622 ⟨trivial, a35621, trivial, trivial, trivial⟩

theorem a35623 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0890.g35623 ⟨trivial, trivial, trivial, trivial⟩

theorem a35624 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0890.g35624 ⟨trivial, trivial, trivial, trivial⟩

theorem a35625 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35625 ⟨trivial, a35624, trivial⟩

theorem a35626 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0890.g35626 ⟨trivial, a35625, trivial, a35623, trivial⟩

theorem a35627 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35627 ⟨trivial, a35626, trivial⟩

theorem a35628 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0890.g35628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35629 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0890.g35629 ⟨a35628, a35627, trivial, trivial, trivial, a35622, trivial⟩

theorem a35630 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0890.g35630 ⟨a35629, a35619, trivial⟩

theorem a35631 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35631 ⟨trivial, a35630, trivial⟩

theorem a35632 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0890.g35632 ⟨trivial, trivial, trivial, trivial⟩

theorem a35633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0890.g35633 ⟨trivial, trivial, trivial, trivial⟩

theorem a35634 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0890.g35634 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35635 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0890.g35635 ⟨trivial, trivial, a35634, trivial⟩

theorem a35636 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0890.g35636 ⟨trivial, a35635, trivial⟩

theorem a35637 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0890.g35637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35638 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0890.g35638 ⟨a35637, a35636, trivial, a35633, trivial⟩

theorem a35639 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0890.g35639 ⟨trivial, trivial, trivial, trivial⟩

theorem a35640 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0891.g35640 ⟨trivial, trivial, trivial, trivial⟩

theorem a35641 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35641 ⟨trivial, a35640, trivial⟩

theorem a35642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0891.g35642 ⟨trivial, a35641, trivial, a35639, trivial⟩

theorem a35643 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35643 ⟨trivial, a35642, trivial⟩

theorem a35644 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0891.g35644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35645 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0891.g35645 ⟨a35644, a35643, a35638, trivial⟩

theorem a35646 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0891.g35646 ⟨a35645, trivial⟩

theorem a35647 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0891.g35647 ⟨trivial, a35646, trivial, trivial, trivial, trivial, a35632, trivial⟩

theorem a35648 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0891.g35648 ⟨a35647, a35631, a35604, trivial, trivial, a35593, trivial⟩

theorem a35649 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0891.g35649 ⟨a35648, trivial, trivial⟩

theorem a35650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0891.g35650 ⟨a35649, trivial, trivial⟩

theorem a35651 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0891.g35651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0891.g35652 ⟨a35651, trivial, trivial, trivial⟩

theorem a35653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35653 ⟨trivial, a35652, trivial⟩

theorem a35654 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0891.g35654 ⟨trivial, trivial, a35653, trivial⟩

theorem a35655 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35655 ⟨trivial, a35654, trivial⟩

theorem a35656 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35656 ⟨trivial, a35655, trivial⟩

theorem a35657 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0891.g35657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35658 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0891.g35658 ⟨a35657, a35656, trivial, trivial, trivial⟩

theorem a35659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0891.g35659 ⟨a35658, trivial, trivial⟩

theorem a35660 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0891.g35660 ⟨trivial, trivial, trivial, trivial⟩

theorem a35661 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35661 ⟨trivial, a35660, trivial⟩

theorem a35662 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35662 ⟨trivial, a35661, trivial⟩

theorem a35663 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0891.g35663 ⟨trivial, a35662, trivial, trivial, trivial⟩

theorem a35664 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0891.g35664 ⟨a35663, trivial, trivial⟩

theorem a35665 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35665 ⟨trivial, a35664, trivial⟩

theorem a35666 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0891.g35666 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35667 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0891.g35667 ⟨a35666, trivial, trivial, trivial⟩

theorem a35668 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35668 ⟨trivial, a35667, trivial⟩

theorem a35669 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0891.g35669 ⟨trivial, trivial, a35668, trivial⟩

theorem a35670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35670 ⟨trivial, a35669, trivial⟩

theorem a35671 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35671 ⟨trivial, a35670, trivial⟩

theorem a35672 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0891.g35672 ⟨trivial, a35671, trivial, trivial⟩

theorem a35673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0891.g35673 ⟨trivial, trivial, trivial⟩

theorem a35674 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0891.g35674 ⟨trivial, trivial, a35673, trivial⟩

theorem a35675 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35675 ⟨trivial, a35674, trivial⟩

theorem a35676 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35676 ⟨trivial, a35675, trivial⟩

theorem a35677 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0891.g35677 ⟨trivial, a35676, trivial, trivial⟩

theorem a35678 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0891.g35678 ⟨trivial, a35677, trivial⟩

theorem a35679 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0891.g35679 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
