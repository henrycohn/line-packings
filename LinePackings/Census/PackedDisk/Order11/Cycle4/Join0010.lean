module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0040
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0041
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0042
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0043
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0009

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a1600 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0040.g1600 ⟨a1599, trivial, a1597, a1596, trivial⟩

theorem a1601 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1601 ⟨trivial, a1600, trivial⟩

theorem a1602 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1602 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1603 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1603 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1604 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0040.g1604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1605 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0040.g1605 ⟨a1604, trivial, a1603, a1602, trivial⟩

theorem a1606 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1606 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1607 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1607 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1608 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1608 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1609 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1609 ⟨trivial, a1608, trivial⟩

theorem a1610 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0040.g1610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1611 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0040.g1611 ⟨a1610, a1609, trivial, a1607, a1606, trivial, trivial, a1605, trivial⟩

theorem a1612 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0040.g1612 ⟨a1611, a1601, a1594, a1590, trivial, trivial⟩

theorem a1613 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1614 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1614 ⟨trivial, a1613, trivial⟩

theorem a1615 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0040.g1615 ⟨a1614, a1612, trivial⟩

theorem a1616 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1617 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1617 ⟨trivial, a1616, trivial⟩

theorem a1618 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0040.g1618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1619 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0040.g1619 ⟨a1618, a1617, trivial, trivial, trivial, trivial⟩

theorem a1620 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1621 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1622 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0040.g1622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1623 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0040.g1623 ⟨trivial, trivial, a1622, trivial⟩

theorem a1624 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1625 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1625 ⟨trivial, a1624, trivial⟩

theorem a1626 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0040.g1626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1627 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0040.g1627 ⟨a1626, a1625, trivial, trivial, trivial, trivial, trivial⟩

theorem a1628 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1628 ⟨trivial, a1627, trivial⟩

theorem a1629 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0040.g1629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1630 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 2 Block0040.g1630 ⟨a1629, a1628, a1623, a1621, a1620, trivial, a1619, trivial⟩

theorem a1631 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 1 Block0040.g1631 ⟨a1630, a1615, a1588, a1581, a1570, trivial, trivial⟩

theorem a1632 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0040.g1632 ⟨a1631, a1568, a1556, trivial, trivial⟩

theorem a1633 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1634 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1634 ⟨trivial, a1633, trivial⟩

theorem a1635 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0040.g1635 ⟨trivial, a1634, trivial⟩

theorem a1636 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0040.g1636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1637 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0040.g1637 ⟨a1636, trivial⟩

theorem a1638 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0040.g1638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1639 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 7 Block0040.g1639 ⟨a1638, a1637, a1635, trivial, trivial, trivial, trivial⟩

theorem a1640 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0041.g1640 ⟨a1639, trivial, trivial⟩

theorem a1641 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1641 ⟨trivial, trivial, trivial, trivial⟩

theorem a1642 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1642 ⟨trivial, a1641, trivial⟩

theorem a1643 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0041.g1643 ⟨trivial, a1642, trivial, trivial⟩

theorem a1644 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1644 ⟨trivial, a1643, trivial⟩

theorem a1645 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0041.g1645 ⟨a1644, trivial⟩

theorem a1646 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1646 ⟨trivial, trivial, trivial, trivial⟩

theorem a1647 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1647 ⟨trivial, trivial, trivial, trivial⟩

theorem a1648 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1648 ⟨trivial, a1647, trivial⟩

theorem a1649 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0041.g1649 ⟨trivial, a1648, a1646, trivial⟩

theorem a1650 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0041.g1650 ⟨a1649, a1645, a1640, trivial⟩

theorem a1651 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1651 ⟨trivial, trivial, trivial, trivial⟩

theorem a1652 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0041.g1652 ⟨a1651, trivial, trivial⟩

theorem a1653 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1653 ⟨trivial, trivial, trivial, trivial⟩

theorem a1654 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0041.g1654 ⟨a1653, a1652, trivial⟩

theorem a1655 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1656 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0041.g1656 ⟨a1655, trivial, trivial, trivial⟩

theorem a1657 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1657 ⟨trivial, a1656, trivial⟩

theorem a1658 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1658 ⟨trivial, a1657, trivial⟩

theorem a1659 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1659 ⟨trivial, trivial, trivial, trivial⟩

theorem a1660 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0041.g1660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1661 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0041.g1661 ⟨a1660, trivial⟩

theorem a1662 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0041.g1662 ⟨trivial, trivial, trivial, trivial, a1661, trivial⟩

theorem a1663 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0041.g1663 ⟨a1662, a1659, trivial, trivial⟩

theorem a1664 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1665 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1665 ⟨trivial, a1664, trivial⟩

theorem a1666 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1666 ⟨trivial, a1665, trivial⟩

theorem a1667 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1667 ⟨trivial, trivial, trivial, trivial⟩

theorem a1668 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0041.g1668 ⟨a1667, trivial⟩

theorem a1669 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0041.g1669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1670 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0041.g1670 ⟨trivial, trivial, trivial, trivial, trivial, a1669, trivial⟩

theorem a1671 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0041.g1671 ⟨a1670, a1668, a1666, trivial, trivial, a1663, trivial⟩

theorem a1672 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0041.g1672 ⟨a1671, a1658, trivial, trivial⟩

theorem a1673 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0041.g1673 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1674 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0041.g1674 ⟨a1673, trivial, trivial, trivial⟩

theorem a1675 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0041.g1675 ⟨trivial, trivial, trivial⟩

theorem a1676 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0041.g1676 ⟨trivial, trivial, trivial, trivial, a1675, trivial⟩

theorem a1677 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0041.g1677 ⟨a1676, trivial, trivial, trivial, trivial⟩

theorem a1678 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0041.g1678 ⟨trivial, a1677, trivial⟩

theorem a1679 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0041.g1679 ⟨trivial, trivial, trivial, trivial⟩

theorem a1680 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0042.g1680 ⟨a1679, a1678, a1674, trivial⟩

theorem a1681 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0042.g1681 ⟨trivial, trivial, trivial⟩

theorem a1682 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0042.g1682 ⟨trivial, trivial, trivial⟩

theorem a1683 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1684 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1684 ⟨trivial, a1683, trivial⟩

theorem a1685 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1685 ⟨trivial, trivial, trivial, trivial⟩

theorem a1686 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0042.g1686 ⟨trivial, trivial, trivial, trivial, trivial, a1685, trivial⟩

theorem a1687 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0042.g1687 ⟨a1686, trivial, trivial, trivial, a1684, trivial⟩

theorem a1688 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0042.g1688 ⟨a1687, a1682, a1681, trivial⟩

theorem a1689 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1689 ⟨trivial, a1688, trivial⟩

theorem a1690 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1690 ⟨trivial, trivial, trivial, trivial⟩

theorem a1691 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1691 ⟨trivial, a1690, trivial⟩

theorem a1692 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1693 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0042.g1693 ⟨trivial, trivial, a1692, trivial⟩

theorem a1694 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1695 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1695 ⟨trivial, a1694, trivial⟩

theorem a1696 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1696 ⟨trivial, trivial, trivial, trivial⟩

theorem a1697 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1697 ⟨trivial, a1696, trivial⟩

theorem a1698 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0042.g1698 ⟨trivial, a1697, trivial, trivial, trivial, trivial, a1695, trivial⟩

theorem a1699 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0042.g1699 ⟨a1698, trivial, a1693, a1691, trivial⟩

theorem a1700 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0042.g1700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1701 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1702 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1702 ⟨trivial, a1701, trivial⟩

theorem a1703 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0042.g1703 ⟨trivial, a1702, a1700, trivial⟩

theorem a1704 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0042.g1704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1705 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0042.g1705 ⟨a1704, trivial, trivial, trivial, trivial, trivial⟩

theorem a1706 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1706 ⟨trivial, a1705, trivial⟩

theorem a1707 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0042.g1707 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1708 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0042.g1708 ⟨trivial, trivial, trivial, trivial⟩

theorem a1709 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0042.g1709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1710 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1710 ⟨trivial, a1709, trivial⟩

theorem a1711 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0042.g1711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1712 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0042.g1712 ⟨a1711, a1710, a1708, trivial, trivial, trivial, a1707, trivial⟩

theorem a1713 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0042.g1713 ⟨a1712, a1706, a1703, trivial, trivial, a1699, trivial⟩

theorem a1714 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0042.g1714 ⟨a1713, a1689, a1680, trivial, trivial⟩

theorem a1715 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0042.g1715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1716 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0042.g1716 ⟨a1715, trivial, trivial, trivial, trivial⟩

theorem a1717 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0042.g1717 ⟨trivial, a1716, trivial⟩

theorem a1718 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0042.g1718 ⟨a1717, a1714, trivial⟩

theorem a1719 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0042.g1719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1720 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0043.g1720 ⟨a1719, trivial, trivial, trivial, trivial⟩

theorem a1721 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0043.g1721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1722 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0043.g1722 ⟨a1721, trivial, trivial, trivial, trivial⟩

theorem a1723 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1723 ⟨trivial, a1722, trivial⟩

theorem a1724 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0043.g1724 ⟨trivial, a1723, a1720, trivial⟩

theorem a1725 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0043.g1725 ⟨a1724, a1718, a1672, trivial⟩

theorem a1726 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1727 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 29 Block0043.g1727 ⟨trivial, trivial, trivial, a1726, trivial, trivial⟩

theorem a1728 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1729 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0043.g1729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1730 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1730 ⟨trivial, trivial, a1729, trivial⟩

theorem a1731 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0043.g1731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1732 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0043.g1732 ⟨a1731, trivial, a1730, trivial, trivial⟩

theorem a1733 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1734 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1735 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1736 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1736 ⟨trivial, a1735, trivial⟩

theorem a1737 : GoodAt (mkPar 11 4) tab11 [0, 7, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1738 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0043.g1738 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1737, trivial⟩

theorem a1739 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0043.g1739 ⟨a1738, a1736, trivial, a1734, a1733, trivial, trivial, a1732, trivial⟩

theorem a1740 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0043.g1740 ⟨a1739, a1728, a1727, trivial, trivial⟩

theorem a1741 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1741 ⟨trivial, trivial, trivial, trivial⟩

theorem a1742 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1742 ⟨trivial, trivial, trivial, trivial⟩

theorem a1743 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1743 ⟨trivial, a1742, trivial⟩

theorem a1744 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0043.g1744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1745 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0043.g1745 ⟨a1744, a1743, trivial, trivial, trivial⟩

theorem a1746 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0043.g1746 ⟨trivial, trivial, a1745, trivial⟩

theorem a1747 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1747 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1748 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1748 ⟨trivial, a1747, trivial⟩

theorem a1749 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1749 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1750 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0043.g1750 ⟨a1749, a1748, a1746, trivial⟩

theorem a1751 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0043.g1751 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1752 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0043.g1752 ⟨a1751, trivial, trivial, trivial⟩

theorem a1753 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0043.g1753 ⟨trivial, a1752, trivial⟩

theorem a1754 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0043.g1754 ⟨trivial, trivial, trivial, trivial⟩

theorem a1755 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0043.g1755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1754, trivial⟩

theorem a1756 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0043.g1756 ⟨a1755, a1753, trivial, trivial, trivial⟩

theorem a1757 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0043.g1757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1758 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0043.g1758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1759 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0043.g1759 ⟨a1758, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
