module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0044
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0045
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0046
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0047
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0007
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0009
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0010

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a1760 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1760 ⟨trivial, a1759, trivial⟩

theorem a1761 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0044.g1761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1762 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0044.g1762 ⟨a1761, a1760, trivial, trivial, trivial, trivial, trivial⟩

theorem a1763 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1763 ⟨trivial, a1762, trivial⟩

theorem a1764 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0044.g1764 ⟨trivial, a1763, trivial, trivial, trivial, trivial, trivial, trivial, a1758, trivial⟩

theorem a1765 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0044.g1765 ⟨a1764, a1755, a1732, trivial, trivial, trivial, a1731, trivial⟩

theorem a1766 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0044.g1766 ⟨a1765, a1711, a1597, trivial, trivial⟩

theorem a1767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1767 ⟨trivial, trivial, trivial, trivial⟩

theorem a1768 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1768 ⟨trivial, a1767, trivial⟩

theorem a1769 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0044.g1769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1770 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0044.g1770 ⟨a1769, trivial, a1768, trivial, trivial⟩

theorem a1771 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1771 ⟨trivial, a1770, trivial⟩

theorem a1772 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0044.g1772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1773 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1773 ⟨trivial, a1772, trivial⟩

theorem a1774 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0044.g1774 ⟨trivial, a1773, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1775 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0044.g1775 ⟨a1774, a1771, trivial, trivial, trivial⟩

theorem a1776 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1776 ⟨trivial, a1775, trivial⟩

theorem a1777 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0044.g1777 ⟨a1776, a1766, trivial⟩

theorem a1778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1778 ⟨trivial, trivial, trivial, trivial⟩

theorem a1779 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0044.g1779 ⟨trivial, trivial, a1778, trivial⟩

theorem a1780 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1780 ⟨trivial, trivial, trivial, trivial⟩

theorem a1781 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1781 ⟨trivial, a1780, trivial⟩

theorem a1782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0044.g1782 ⟨trivial, a1781, a1779, trivial⟩

theorem a1783 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1783 ⟨trivial, trivial, trivial, trivial⟩

theorem a1784 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0044.g1784 ⟨trivial, trivial, a1783, trivial⟩

theorem a1785 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0044.g1785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1786 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0044.g1786 ⟨a1785, trivial, trivial, trivial⟩

theorem a1787 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1787 ⟨trivial, a1786, trivial⟩

theorem a1788 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0044.g1788 ⟨trivial, a1787, a1784, a1782, trivial⟩

theorem a1789 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0044.g1789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1790 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0044.g1790 ⟨trivial, a1789, trivial⟩

theorem a1791 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0044.g1791 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1792 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0044.g1792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1791, trivial⟩

theorem a1793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0044.g1793 ⟨a1792, a1790, trivial, trivial⟩

theorem a1794 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0044.g1794 ⟨trivial, trivial, a1793, trivial⟩

theorem a1795 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1795 ⟨trivial, trivial, trivial, trivial⟩

theorem a1796 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1796 ⟨trivial, trivial, trivial, trivial⟩

theorem a1797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 26 Block0044.g1797 ⟨trivial, trivial, a1796, trivial, a1795, trivial⟩

theorem a1798 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0044.g1798 ⟨trivial, trivial, trivial, trivial⟩

theorem a1799 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0044.g1799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1800 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0045.g1800 ⟨a1799, a1798, a1797, trivial⟩

theorem a1801 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0045.g1801 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1802 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0045.g1802 ⟨trivial, a1801, trivial⟩

theorem a1803 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0045.g1803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1804 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0045.g1804 ⟨a1803, trivial, a1802, trivial, trivial⟩

theorem a1805 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0045.g1805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1806 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0045.g1806 ⟨trivial, trivial, a1805, trivial⟩

theorem a1807 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0045.g1807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1808 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0045.g1808 ⟨trivial, trivial, trivial⟩

theorem a1809 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0045.g1809 ⟨trivial, a1808, trivial, trivial⟩

theorem a1810 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0045.g1810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1811 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0045.g1811 ⟨trivial, a1810, trivial⟩

theorem a1812 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0045.g1812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1813 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 14 Block0045.g1813 ⟨a1812, a1811, a1809, a1807, a1806, trivial, trivial, trivial, a1804, trivial⟩

theorem a1814 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0045.g1814 ⟨a1813, trivial, a1800, trivial, trivial⟩

theorem a1815 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0045.g1815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1816 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0045.g1816 ⟨trivial, a1815, trivial⟩

theorem a1817 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0045.g1817 ⟨a1816, a1814, trivial⟩

theorem a1818 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0045.g1818 ⟨trivial, trivial, trivial, trivial⟩

theorem a1819 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0045.g1819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1820 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0045.g1820 ⟨a1819, trivial, trivial, a1818, trivial, trivial⟩

theorem a1821 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0045.g1821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1822 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0045.g1822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1823 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0045.g1823 ⟨trivial, trivial, a1822, trivial⟩

theorem a1824 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0045.g1824 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1825 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0045.g1825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1826 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0045.g1826 ⟨trivial, a1825, trivial⟩

theorem a1827 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0045.g1827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1828 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0045.g1828 ⟨a1827, a1826, trivial, a1824, trivial, trivial⟩

theorem a1829 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0045.g1829 ⟨trivial, a1828, trivial⟩

theorem a1830 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0045.g1830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1831 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0045.g1831 ⟨a1830, a1829, a1823, trivial, a1821, trivial, trivial, trivial, a1820, trivial⟩

theorem a1832 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0045.g1832 ⟨a1831, a1817, a1794, a1788, trivial, trivial⟩

theorem a1833 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0045.g1833 ⟨trivial, trivial, trivial, trivial⟩

theorem a1834 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0045.g1834 ⟨a1833, trivial, trivial⟩

theorem a1835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0045.g1835 ⟨trivial, trivial, trivial, trivial⟩

theorem a1836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0045.g1836 ⟨trivial, trivial, a1835, trivial⟩

theorem a1837 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0045.g1837 ⟨trivial, trivial, trivial, trivial⟩

theorem a1838 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0045.g1838 ⟨trivial, a1837, trivial⟩

theorem a1839 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0045.g1839 ⟨trivial, a1838, a1836, trivial⟩

theorem a1840 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0046.g1840 ⟨trivial, trivial, trivial⟩

theorem a1841 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0046.g1841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0046.g1842 ⟨a1841, trivial, a1840, trivial, trivial⟩

theorem a1843 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0046.g1843 ⟨trivial, trivial, a1842, trivial⟩

theorem a1844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0046.g1844 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1845 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0046.g1845 ⟨trivial, trivial, trivial, trivial⟩

theorem a1846 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0046.g1846 ⟨trivial, a1845, a1844, trivial⟩

theorem a1847 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0046.g1847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1848 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0046.g1848 ⟨a1847, trivial, trivial, trivial⟩

theorem a1849 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0046.g1849 ⟨trivial, trivial, trivial, trivial⟩

theorem a1850 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0046.g1850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1849, trivial⟩

theorem a1851 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0046.g1851 ⟨a1850, trivial, trivial, trivial⟩

theorem a1852 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1852 ⟨trivial, a1851, trivial⟩

theorem a1853 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0046.g1853 ⟨trivial, a1852, a1848, trivial⟩

theorem a1854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0046.g1854 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1855 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1855 ⟨trivial, a1854, trivial⟩

theorem a1856 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0046.g1856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1857 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0046.g1857 ⟨a1856, trivial, a1855, trivial, trivial⟩

theorem a1858 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0046.g1858 ⟨trivial, trivial, trivial, trivial⟩

theorem a1859 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0046.g1859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1860 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0046.g1860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1861 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1861 ⟨trivial, a1860, trivial⟩

theorem a1862 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0046.g1862 ⟨trivial, a1861, a1859, trivial⟩

theorem a1863 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0046.g1863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1864 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1864 ⟨trivial, a1863, trivial⟩

theorem a1865 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0046.g1865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1866 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0046.g1866 ⟨a1865, a1864, a1862, trivial, a1858, trivial, trivial, trivial, a1857, trivial⟩

theorem a1867 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0046.g1867 ⟨a1866, trivial, a1853, a1846, trivial, trivial⟩

theorem a1868 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0046.g1868 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1869 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1869 ⟨trivial, a1868, trivial⟩

theorem a1870 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0046.g1870 ⟨a1869, a1867, trivial⟩

theorem a1871 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0046.g1871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1872 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 31 Block0046.g1872 ⟨a1871, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1873 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0046.g1873 ⟨trivial, trivial, trivial, trivial⟩

theorem a1874 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0046.g1874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1875 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1875 ⟨trivial, a1874, trivial⟩

theorem a1876 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0046.g1876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1877 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0046.g1877 ⟨a1876, a1875, trivial, trivial, trivial, trivial, trivial⟩

theorem a1878 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0046.g1878 ⟨trivial, a1877, trivial⟩

theorem a1879 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0046.g1879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1880 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0047.g1880 ⟨a1879, a1878, a1873, trivial, trivial, trivial, trivial, a1872, trivial⟩

theorem a1881 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0047.g1881 ⟨a1880, a1870, a1843, a1839, trivial, trivial⟩

theorem a1882 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0047.g1882 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1883 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0047.g1883 ⟨trivial, a1882, trivial⟩

theorem a1884 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0047.g1884 ⟨trivial, a1883, trivial, trivial, trivial, trivial⟩

theorem a1885 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0047.g1885 ⟨trivial, a1884, trivial⟩

theorem a1886 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0047.g1886 ⟨a1885, a1881, trivial⟩

theorem a1887 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0047.g1887 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1888 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0047.g1888 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1889 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0047.g1889 ⟨trivial, trivial, trivial, trivial⟩

theorem a1890 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0047.g1890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1891 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0047.g1891 ⟨trivial, trivial, trivial, trivial⟩

theorem a1892 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0047.g1892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1893 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0047.g1893 ⟨a1892, trivial, a1891, a1890, trivial, trivial⟩

theorem a1894 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0047.g1894 ⟨trivial, a1893, trivial⟩

theorem a1895 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0047.g1895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1896 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 1 Block0047.g1896 ⟨a1895, a1894, a1889, a1888, a1887, trivial, trivial⟩

theorem a1897 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0047.g1897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1898 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0047.g1898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1899 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0047.g1899 ⟨trivial, trivial, a1898, trivial⟩

theorem a1900 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0047.g1900 ⟨trivial, trivial, trivial⟩

theorem a1901 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0047.g1901 ⟨trivial, a1900, trivial, trivial⟩

theorem a1902 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0047.g1902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1903 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 23 Block0047.g1903 ⟨a1902, trivial, a1901, trivial, trivial, trivial, trivial⟩

theorem a1904 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0047.g1904 ⟨trivial, a1903, trivial⟩

theorem a1905 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0047.g1905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1906 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 3 Block0047.g1906 ⟨a1905, a1904, a1899, a1897, trivial, trivial, trivial⟩

theorem a1907 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0047.g1907 ⟨trivial, a1906, trivial⟩

theorem a1908 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0047.g1908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1909 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0047.g1909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1910 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0047.g1910 ⟨a1909, trivial⟩

theorem a1911 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 62 Block0047.g1911 ⟨a1910, trivial, trivial, trivial, trivial, trivial, a1908, trivial⟩

theorem a1912 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0047.g1912 ⟨a1911, a1907, trivial, trivial, trivial, trivial, trivial, a1896, trivial⟩

theorem a1913 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0047.g1913 ⟨a1912, a1886, a1834, trivial, trivial, trivial, a1832, trivial⟩

theorem a1914 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0047.g1914 ⟨a1913, a1777, trivial, trivial, a1590, trivial⟩

theorem a1915 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0047.g1915 ⟨a1914, a1260, trivial⟩

theorem a1916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0047.g1916 ⟨a1915, trivial⟩

theorem a1917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0047.g1917 ⟨a1916, trivial⟩

theorem a1918 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0047.g1918 ⟨a1917, trivial⟩

theorem a1919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0047.g1919 ⟨a1918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
