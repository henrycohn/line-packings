module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0040
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0041
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0042
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0043
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0009

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a1600 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0040.g1600 ⟨trivial, trivial, trivial⟩

theorem a1601 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1602 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0040.g1602 ⟨a1601, trivial, a1600, trivial⟩

theorem a1603 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0040.g1603 ⟨trivial, trivial, trivial⟩

theorem a1604 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1604 ⟨trivial, a1603, trivial⟩

theorem a1605 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1606 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0040.g1606 ⟨trivial, trivial, trivial, trivial, trivial, a1605, trivial⟩

theorem a1607 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0040.g1607 ⟨a1606, a1604, trivial, trivial, trivial, a1602, trivial⟩

theorem a1608 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0040.g1608 ⟨a1607, a1599, trivial, trivial⟩

theorem a1609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0040.g1609 ⟨trivial, trivial, trivial⟩

theorem a1610 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0040.g1610 ⟨trivial, trivial, trivial⟩

theorem a1611 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1612 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0040.g1612 ⟨a1611, trivial, a1610, trivial⟩

theorem a1613 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0040.g1613 ⟨trivial, trivial, trivial⟩

theorem a1614 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1614 ⟨trivial, a1613, trivial⟩

theorem a1615 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1616 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0040.g1616 ⟨trivial, trivial, trivial, trivial, trivial, a1615, trivial⟩

theorem a1617 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0040.g1617 ⟨a1616, a1614, trivial, trivial, trivial, a1612, trivial⟩

theorem a1618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0040.g1618 ⟨a1617, a1609, trivial, trivial⟩

theorem a1619 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1619 ⟨trivial, a1618, trivial⟩

theorem a1620 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1620 ⟨trivial, trivial, trivial, trivial⟩

theorem a1621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0040.g1621 ⟨a1620, a1619, a1608, trivial⟩

theorem a1622 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1622 ⟨trivial, trivial, trivial, trivial⟩

theorem a1623 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1623 ⟨trivial, trivial, trivial, trivial⟩

theorem a1624 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0040.g1624 ⟨trivial, trivial, a1623, a1622, trivial⟩

theorem a1625 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0040.g1625 ⟨a1624, a1621, trivial⟩

theorem a1626 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1626 ⟨trivial, trivial, trivial, trivial⟩

theorem a1627 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1627 ⟨trivial, a1626, trivial⟩

theorem a1628 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0040.g1628 ⟨a1627, trivial⟩

theorem a1629 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1630 ⟨trivial, a1629, trivial⟩

theorem a1631 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1631 ⟨trivial, a1630, trivial⟩

theorem a1632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1632 ⟨trivial, a1631, trivial⟩

theorem a1633 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0040.g1634 ⟨a1633, trivial, trivial, a1632, trivial⟩

theorem a1635 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1635 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1636 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0040.g1636 ⟨a1635, a1634, trivial⟩

theorem a1637 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1638 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0040.g1638 ⟨trivial, trivial, trivial, a1637, trivial⟩

theorem a1639 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1639 ⟨trivial, a1638, trivial⟩

theorem a1640 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0041.g1640 ⟨trivial, trivial, a1639, trivial⟩

theorem a1641 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1641 ⟨trivial, trivial, trivial⟩

theorem a1642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1643 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1643 ⟨trivial, a1642, trivial⟩

theorem a1644 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0041.g1644 ⟨trivial, trivial, a1643, trivial⟩

theorem a1645 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1645 ⟨trivial, a1644, trivial⟩

theorem a1646 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1646 ⟨trivial, trivial, trivial, trivial⟩

theorem a1647 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0041.g1647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1646, trivial⟩

theorem a1648 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 118 Block0041.g1648 ⟨a1647, a1645, trivial, trivial, trivial, a1641, trivial, trivial, a1640, trivial⟩

theorem a1649 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0041.g1649 ⟨a1648, trivial, a1636, trivial, trivial⟩

theorem a1650 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1650 ⟨trivial, trivial, trivial⟩

theorem a1651 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1651 ⟨trivial, a1650, trivial⟩

theorem a1652 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0041.g1652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1653 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0041.g1653 ⟨a1652, a1651, trivial, trivial, trivial⟩

theorem a1654 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1654 ⟨trivial, trivial, trivial⟩

theorem a1655 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1655 ⟨trivial, a1654, trivial⟩

theorem a1656 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0041.g1656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1657 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0041.g1657 ⟨a1656, a1655, trivial, trivial, trivial⟩

theorem a1658 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1658 ⟨trivial, a1657, trivial⟩

theorem a1659 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0041.g1659 ⟨trivial, a1658, a1653, trivial⟩

theorem a1660 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1660 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1661 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0041.g1661 ⟨a1660, a1659, trivial⟩

theorem a1662 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0041.g1662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1663 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0041.g1663 ⟨a1662, trivial, trivial, trivial⟩

theorem a1664 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1664 ⟨trivial, trivial, trivial, trivial⟩

theorem a1665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1665 ⟨trivial, trivial, trivial, trivial⟩

theorem a1666 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0041.g1666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1665, trivial⟩

theorem a1667 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0041.g1667 ⟨a1666, a1664, trivial, trivial⟩

theorem a1668 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1668 ⟨trivial, a1667, trivial⟩

theorem a1669 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0041.g1669 ⟨trivial, a1668, a1663, trivial⟩

theorem a1670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1671 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1671 ⟨trivial, a1670, trivial⟩

theorem a1672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1672 ⟨trivial, trivial, trivial, trivial⟩

theorem a1673 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1673 ⟨trivial, a1672, trivial⟩

theorem a1674 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1674 ⟨trivial, a1673, trivial⟩

theorem a1675 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1675 ⟨trivial, a1674, trivial⟩

theorem a1676 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0041.g1676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1677 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0041.g1677 ⟨trivial, trivial, trivial, a1676, trivial⟩

theorem a1678 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1678 ⟨trivial, a1677, trivial⟩

theorem a1679 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0041.g1679 ⟨trivial, trivial, a1678, trivial⟩

theorem a1680 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1680 ⟨trivial, trivial, trivial, trivial⟩

theorem a1681 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1681 ⟨trivial, a1680, trivial⟩

theorem a1682 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0042.g1682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1683 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0042.g1683 ⟨a1682, a1681, trivial, trivial, trivial, trivial, trivial, a1679, trivial⟩

theorem a1684 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0042.g1684 ⟨a1683, a1675, a1671, trivial, trivial⟩

theorem a1685 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1685 ⟨trivial, a1684, trivial⟩

theorem a1686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1687 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0042.g1687 ⟨trivial, trivial, a1686, trivial⟩

theorem a1688 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1689 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1689 ⟨trivial, a1688, trivial⟩

theorem a1690 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0042.g1690 ⟨trivial, trivial, a1689, trivial⟩

theorem a1691 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1691 ⟨trivial, a1690, trivial⟩

theorem a1692 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0042.g1692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1693 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0042.g1693 ⟨a1692, a1691, trivial, a1687, trivial, trivial⟩

theorem a1694 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1694 ⟨trivial, trivial, trivial, trivial⟩

theorem a1695 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1695 ⟨trivial, a1694, trivial⟩

theorem a1696 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1697 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1697 ⟨trivial, a1696, trivial⟩

theorem a1698 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0042.g1698 ⟨trivial, a1697, trivial, trivial⟩

theorem a1699 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1699 ⟨trivial, trivial, trivial, trivial⟩

theorem a1700 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1700 ⟨trivial, a1699, trivial⟩

theorem a1701 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0042.g1701 ⟨trivial, a1700, trivial, trivial, trivial, trivial⟩

theorem a1702 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1702 ⟨trivial, a1701, trivial⟩

theorem a1703 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0042.g1703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1704 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 30 Block0042.g1704 ⟨a1703, a1702, a1698, a1695, trivial, trivial, trivial, trivial, a1693, trivial⟩

theorem a1705 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0042.g1705 ⟨a1704, a1685, a1669, a1661, trivial, trivial, trivial, a1649, trivial⟩

theorem a1706 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0042.g1706 ⟨a1705, a1628, a1625, trivial, trivial⟩

theorem a1707 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0042.g1707 ⟨trivial, trivial, trivial⟩

theorem a1708 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0042.g1708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1709 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0042.g1709 ⟨a1708, trivial, a1707, trivial, trivial⟩

theorem a1710 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1710 ⟨trivial, a1709, trivial⟩

theorem a1711 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0042.g1711 ⟨a1710, a1706, trivial⟩

theorem a1712 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0042.g1713 ⟨trivial, trivial, a1712, trivial, trivial⟩

theorem a1714 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1714 ⟨trivial, a1713, trivial⟩

theorem a1715 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0042.g1715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1716 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0042.g1716 ⟨a1715, trivial, trivial, trivial⟩

theorem a1717 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1717 ⟨trivial, trivial, trivial, trivial⟩

theorem a1718 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1718 ⟨trivial, a1717, trivial⟩

theorem a1719 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0042.g1719 ⟨trivial, a1718, trivial, a1716, trivial⟩

theorem a1720 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1720 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1721 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1721 ⟨trivial, a1720, trivial⟩

theorem a1722 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0043.g1722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1723 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0043.g1723 ⟨a1722, trivial, a1721, trivial, trivial⟩

theorem a1724 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1725 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1725 ⟨trivial, a1724, trivial⟩

theorem a1726 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1727 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1728 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1728 ⟨trivial, a1727, trivial⟩

theorem a1729 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0043.g1729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1730 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0043.g1730 ⟨a1729, a1728, a1726, trivial, a1725, trivial, trivial, trivial, a1723, trivial⟩

theorem a1731 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0043.g1731 ⟨a1730, trivial, a1719, a1714, trivial, trivial⟩

theorem a1732 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0043.g1732 ⟨trivial, trivial, trivial⟩

theorem a1733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1734 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1734 ⟨trivial, trivial, a1733, trivial⟩

theorem a1735 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1735 ⟨trivial, trivial, trivial, trivial⟩

theorem a1736 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1736 ⟨trivial, trivial, a1735, trivial⟩

theorem a1737 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1738 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1738 ⟨trivial, a1737, trivial⟩

theorem a1739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1740 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1740 ⟨trivial, a1739, trivial⟩

theorem a1741 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1741 ⟨trivial, trivial, a1740, trivial⟩

theorem a1742 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0043.g1742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1743 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 126 Block0043.g1743 ⟨a1742, trivial, trivial, trivial, trivial, trivial, trivial, a1741, trivial⟩

theorem a1744 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0043.g1744 ⟨a1743, trivial, a1738, trivial, trivial⟩

theorem a1745 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1745 ⟨trivial, a1744, trivial⟩

theorem a1746 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0043.g1746 ⟨trivial, trivial, trivial⟩

theorem a1747 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0043.g1747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1748 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0043.g1748 ⟨a1747, trivial, trivial, a1746, trivial, trivial⟩

theorem a1749 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1749 ⟨trivial, trivial, trivial, trivial⟩

theorem a1750 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1750 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1751 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1751 ⟨trivial, a1750, trivial⟩

theorem a1752 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0043.g1752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1753 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 110 Block0043.g1753 ⟨a1752, a1751, trivial, trivial, a1749, trivial, trivial, trivial, a1748, trivial⟩

theorem a1754 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0043.g1754 ⟨a1753, a1745, a1736, a1734, trivial, trivial⟩

theorem a1755 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1755 ⟨trivial, a1754, trivial⟩

theorem a1756 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1757 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1757 ⟨trivial, a1756, trivial⟩

theorem a1758 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0043.g1758 ⟨trivial, a1757, trivial, trivial, trivial, trivial, trivial⟩

theorem a1759 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1759 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
