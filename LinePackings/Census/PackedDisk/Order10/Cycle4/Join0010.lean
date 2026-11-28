module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0040
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0041
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0042
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0043
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0009

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a1600 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1601 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0040.g1601 ⟨trivial, trivial, a1600, trivial⟩

theorem a1602 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1602 ⟨trivial, trivial, trivial, trivial⟩

theorem a1603 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1603 ⟨trivial, a1602, trivial⟩

theorem a1604 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0040.g1604 ⟨trivial, a1603, trivial, trivial, trivial, a1601, trivial⟩

theorem a1605 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0040.g1605 ⟨a1604, a1599, a1595, trivial, trivial, a1592, trivial⟩

theorem a1606 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0040.g1606 ⟨a1605, trivial, trivial⟩

theorem a1607 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1608 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0040.g1608 ⟨a1607, trivial, trivial, trivial⟩

theorem a1609 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1610 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0040.g1610 ⟨a1609, a1608, trivial⟩

theorem a1611 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1611 ⟨trivial, a1610, trivial⟩

theorem a1612 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1612 ⟨trivial, trivial, trivial, trivial⟩

theorem a1613 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1613 ⟨trivial, a1612, trivial⟩

theorem a1614 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0040.g1614 ⟨trivial, a1613, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1615 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0040.g1615 ⟨a1614, a1611, trivial, trivial⟩

theorem a1616 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1616 ⟨trivial, trivial, trivial, trivial⟩

theorem a1617 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1617 ⟨trivial, a1616, trivial⟩

theorem a1618 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0040.g1618 ⟨trivial, a1617, trivial, trivial, trivial⟩

theorem a1619 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0040.g1619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1618, trivial⟩

theorem a1620 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0040.g1620 ⟨a1619, trivial, trivial, trivial, a1615, trivial⟩

theorem a1621 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0040.g1621 ⟨a1620, a1606, trivial⟩

theorem a1622 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1622 ⟨trivial, a1621, trivial⟩

theorem a1623 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1624 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0040.g1624 ⟨a1623, trivial⟩

theorem a1625 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0040.g1625 ⟨trivial, trivial, trivial, trivial, trivial, a1624, trivial⟩

theorem a1626 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0040.g1626 ⟨a1625, trivial, trivial⟩

theorem a1627 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1628 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0040.g1628 ⟨a1627, trivial, a1626, trivial⟩

theorem a1629 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1629 ⟨trivial, trivial, trivial, trivial⟩

theorem a1630 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0040.g1630 ⟨trivial, trivial, trivial⟩

theorem a1631 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0040.g1631 ⟨trivial, trivial, a1630, trivial⟩

theorem a1632 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1633 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0040.g1633 ⟨a1632, trivial, trivial, trivial, trivial⟩

theorem a1634 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1635 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0040.g1635 ⟨a1634, a1633, trivial⟩

theorem a1636 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1636 ⟨trivial, a1635, trivial⟩

theorem a1637 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1638 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1638 ⟨trivial, a1637, trivial⟩

theorem a1639 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0040.g1639 ⟨trivial, trivial, trivial, trivial⟩

theorem a1640 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1640 ⟨trivial, a1639, trivial⟩

theorem a1641 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0041.g1641 ⟨trivial, a1640, trivial, trivial, trivial, trivial, a1638, trivial⟩

theorem a1642 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0041.g1642 ⟨a1641, a1636, trivial, trivial⟩

theorem a1643 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1644 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0041.g1644 ⟨trivial, trivial, trivial, trivial, trivial, a1643, trivial⟩

theorem a1645 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0041.g1645 ⟨a1644, trivial, a1642, trivial⟩

theorem a1646 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1646 ⟨trivial, a1645, trivial⟩

theorem a1647 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1647 ⟨trivial, trivial, trivial, trivial⟩

theorem a1648 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0041.g1648 ⟨trivial, trivial, trivial, a1647, trivial⟩

theorem a1649 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1649 ⟨trivial, trivial, trivial⟩

theorem a1650 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1650 ⟨trivial, a1649, trivial⟩

theorem a1651 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0041.g1651 ⟨trivial, a1650, trivial, trivial, trivial⟩

theorem a1652 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1652 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1653 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1653 ⟨trivial, a1652, trivial⟩

theorem a1654 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0041.g1654 ⟨trivial, a1653, trivial, a1651, trivial⟩

theorem a1655 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1655 ⟨trivial, a1654, trivial⟩

theorem a1656 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0041.g1656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1657 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0041.g1657 ⟨a1656, a1655, trivial, trivial, trivial, trivial, trivial, a1648, trivial⟩

theorem a1658 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0041.g1658 ⟨a1657, a1646, a1631, a1629, trivial, trivial, a1628, trivial⟩

theorem a1659 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0041.g1659 ⟨a1658, a1622, trivial, trivial⟩

theorem a1660 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1660 ⟨trivial, trivial, trivial, trivial⟩

theorem a1661 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0041.g1661 ⟨a1660, trivial, trivial⟩

theorem a1662 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1662 ⟨trivial, trivial, trivial, trivial⟩

theorem a1663 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0041.g1663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1664 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0041.g1664 ⟨trivial, trivial, a1663, trivial⟩

theorem a1665 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0041.g1665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1666 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0041.g1666 ⟨a1665, a1664, trivial⟩

theorem a1667 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1667 ⟨trivial, trivial, trivial, trivial⟩

theorem a1668 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1668 ⟨trivial, trivial, trivial⟩

theorem a1669 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1669 ⟨trivial, a1668, trivial⟩

theorem a1670 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1670 ⟨trivial, trivial, trivial, trivial⟩

theorem a1671 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0041.g1671 ⟨trivial, trivial, trivial, trivial, trivial, a1670, trivial⟩

theorem a1672 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0041.g1672 ⟨a1671, a1669, a1667, trivial, trivial, a1666, trivial⟩

theorem a1673 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0041.g1673 ⟨a1672, a1662, trivial, trivial⟩

theorem a1674 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1674 ⟨trivial, trivial, trivial⟩

theorem a1675 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1675 ⟨trivial, a1674, trivial⟩

theorem a1676 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1676 ⟨trivial, a1675, trivial⟩

theorem a1677 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1677 ⟨trivial, trivial, trivial, trivial⟩

theorem a1678 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1678 ⟨trivial, trivial, trivial, trivial⟩

theorem a1679 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1679 ⟨trivial, a1678, trivial⟩

theorem a1680 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0042.g1680 ⟨trivial, a1679, trivial, trivial, trivial, trivial, trivial, a1677, trivial⟩

theorem a1681 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0042.g1681 ⟨a1680, a1676, trivial, trivial, trivial⟩

theorem a1682 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1682 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1683 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1683 ⟨trivial, a1682, trivial⟩

theorem a1684 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0042.g1684 ⟨trivial, a1683, trivial, trivial⟩

theorem a1685 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1686 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0042.g1686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1685, trivial⟩

theorem a1687 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0042.g1687 ⟨a1686, trivial, a1684, trivial, trivial, a1681, trivial⟩

theorem a1688 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0042.g1688 ⟨a1687, trivial, a1673, trivial⟩

theorem a1689 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1689 ⟨trivial, trivial, trivial, trivial⟩

theorem a1690 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1690 ⟨trivial, a1689, trivial⟩

theorem a1691 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0042.g1691 ⟨a1690, a1688, trivial⟩

theorem a1692 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0042.g1692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1693 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0042.g1693 ⟨a1692, trivial, trivial, trivial⟩

theorem a1694 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1695 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0042.g1695 ⟨trivial, trivial, trivial, trivial, trivial, a1694, trivial⟩

theorem a1696 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0042.g1696 ⟨a1695, trivial, trivial, a1693, trivial⟩

theorem a1697 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0042.g1697 ⟨trivial, trivial, trivial⟩

theorem a1698 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1698 ⟨trivial, a1697, trivial⟩

theorem a1699 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0042.g1699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1700 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0042.g1700 ⟨a1699, a1698, trivial, trivial, trivial⟩

theorem a1701 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1702 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0042.g1702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1701, trivial⟩

theorem a1703 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0042.g1703 ⟨a1702, trivial, trivial, a1700, trivial⟩

theorem a1704 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1704 ⟨trivial, a1703, trivial⟩

theorem a1705 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1706 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1707 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1707 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1708 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1708 ⟨trivial, a1707, trivial⟩

theorem a1709 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0042.g1709 ⟨trivial, a1708, trivial, trivial, a1706, trivial⟩

theorem a1710 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1710 ⟨trivial, a1709, trivial⟩

theorem a1711 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0042.g1711 ⟨trivial, a1710, trivial, trivial, trivial, trivial, a1705, trivial⟩

theorem a1712 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0042.g1712 ⟨a1711, a1704, trivial, trivial, trivial, trivial, a1696, trivial⟩

theorem a1713 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0042.g1713 ⟨a1712, a1691, a1661, trivial, trivial⟩

theorem a1714 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1714 ⟨trivial, trivial, trivial, trivial⟩

theorem a1715 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1715 ⟨trivial, a1714, trivial⟩

theorem a1716 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0042.g1716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1717 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0042.g1717 ⟨a1716, a1715, trivial, trivial, trivial⟩

theorem a1718 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1718 ⟨trivial, a1717, trivial⟩

theorem a1719 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0042.g1719 ⟨a1718, a1713, trivial⟩

theorem a1720 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1720 ⟨trivial, trivial, trivial, trivial⟩

theorem a1721 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0043.g1721 ⟨trivial, trivial, trivial⟩

theorem a1722 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0043.g1722 ⟨trivial, a1721, trivial, trivial⟩

theorem a1723 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1723 ⟨trivial, trivial, trivial, trivial⟩

theorem a1724 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0043.g1724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1723, trivial⟩

theorem a1725 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0043.g1725 ⟨a1724, a1722, trivial, trivial⟩

theorem a1726 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1727 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0043.g1727 ⟨trivial, trivial, trivial, trivial, trivial, a1726, trivial⟩

theorem a1728 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0043.g1728 ⟨a1727, trivial, a1725, trivial⟩

theorem a1729 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1729 ⟨trivial, a1728, trivial⟩

theorem a1730 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1731 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1732 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0043.g1732 ⟨trivial, trivial, trivial, a1731, trivial⟩

theorem a1733 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1733 ⟨trivial, a1732, trivial⟩

theorem a1734 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0043.g1734 ⟨trivial, a1733, trivial, trivial, trivial, trivial, trivial, a1730, trivial⟩

theorem a1735 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0043.g1735 ⟨a1734, a1729, a1720, trivial, trivial⟩

theorem a1736 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1736 ⟨trivial, trivial, trivial, trivial⟩

theorem a1737 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1737 ⟨trivial, trivial, trivial, trivial⟩

theorem a1738 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1738 ⟨trivial, trivial, a1737, trivial⟩

theorem a1739 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1739 ⟨trivial, trivial, trivial, trivial⟩

theorem a1740 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1740 ⟨trivial, trivial, trivial, trivial⟩

theorem a1741 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0043.g1741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1740, trivial⟩

theorem a1742 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0043.g1742 ⟨a1741, a1739, trivial, trivial, trivial⟩

theorem a1743 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1743 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1744 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1744 ⟨trivial, trivial, a1743, trivial⟩

theorem a1745 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1746 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1746 ⟨trivial, trivial, trivial, trivial⟩

theorem a1747 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0043.g1747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1748 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 46 Block0043.g1748 ⟨a1747, trivial, a1746, trivial, trivial, trivial, a1745, trivial⟩

theorem a1749 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0043.g1749 ⟨a1748, trivial, a1744, a1742, trivial⟩

theorem a1750 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1750 ⟨trivial, a1749, trivial⟩

theorem a1751 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1752 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1752 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1753 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0043.g1753 ⟨trivial, trivial, trivial, trivial, a1752, trivial⟩

theorem a1754 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1754 ⟨trivial, a1753, trivial⟩

theorem a1755 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0043.g1755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1756 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0043.g1756 ⟨a1755, a1754, trivial, trivial, trivial, trivial, trivial, a1751, trivial⟩

theorem a1757 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0043.g1757 ⟨a1756, a1750, a1738, a1736, trivial, trivial⟩

theorem a1758 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1759 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0043.g1759 ⟨a1758, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
